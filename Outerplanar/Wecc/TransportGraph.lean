/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Transport
import Outerplanar.Wecc.TriCone

/-!
# The transport criterion for a graph with replaced edges

`subdivG K u v m` is the graph obtained from a *core* `V` with *kept* edges `K` by adding, for
every `i : ι`, a path `inr ⟨i, 0⟩ – … – inr ⟨i, m i⟩` (`m i + 1` interior vertices) from `u i`
to `v i`. When `K` together with the edges `u i v i` is a graph `G₀`, this is `G₀` with the
edges `u i v i` replaced by paths (the face paths of strips; general strips are recovered with
`wecc_of_core`, `Outerplanar/Wecc/StartBlock.lean`, since the rest of a strip consists of ears
on the edges of its face path).

* `subdivG_proper_iff` — a colouring is proper iff the core part is proper on `K` and every path
  is properly coloured with ends different from the colours of `u i`, `v i`;
* `wZ_subdivG` — the weighted count is the core sum with the path profiles `pathW` on the
  replaced edges;
* `colConst_subdivG` — the constant count is `coreP` with the path constants `pD`, `pA`;
* `transport_subdivG` — **Theorem B^ch**: a labelling of the core that is consistent on the kept
  edges, and the strip inequalities `SI_{τ i}(R i)` of the paths at the core ratios `R i`, give
  the weighted ECC inequality for one list assignment.

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §4 (Theorem B), and
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem B^ch), refereed in
`ai_research_notes/k24free/REFEREE_CASE3.md` and `ai_research_notes/k24free/REFEREE_CHAINS.md`,
§5 (2026-11/12 AI research collaboration on this repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

section Subdiv

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The vertices of `subdivG K u v m`. -/
abbrev SubV (V ι : Type) (m : ι → ℕ) : Type := V ⊕ (Σ i : ι, Fin (m i + 1))

/-- A core vertex is adjacent to an end of a path. -/
def EndAdj (u v : ι → V) (m : ι → ℕ) (a : V) (w : Σ i : ι, Fin (m i + 1)) : Prop :=
  (a = u w.1 ∧ w.2 = 0) ∨ (a = v w.1 ∧ w.2 = Fin.last _)

instance (u v : ι → V) (m : ι → ℕ) (a : V) (w : Σ i : ι, Fin (m i + 1)) :
    Decidable (EndAdj u v m a w) := by
  unfold EndAdj; infer_instance

/-- The adjacency of `subdivG K u v m`. -/
def subAdj (K : SimpleGraph V) (u v : ι → V) (m : ι → ℕ) : SubV V ι m → SubV V ι m → Prop
  | .inl a, .inl b => K.Adj a b
  | .inl a, .inr w => EndAdj u v m a w
  | .inr w, .inl a => EndAdj u v m a w
  | .inr w, .inr w' => w.1 = w'.1 ∧ (w.2.val + 1 = w'.2.val ∨ w'.2.val + 1 = w.2.val)

/-- **The core `K` with paths `u i – … – v i` added.** -/
def subdivG (K : SimpleGraph V) (u v : ι → V) (m : ι → ℕ) : SimpleGraph (SubV V ι m) where
  Adj := subAdj K u v m
  symm := ⟨by
    intro x y h
    rcases x with a | w <;> rcases y with b | w' <;> simp only [subAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases x with a | w <;> simp only [subAdj] at h
    · exact K.loopless.irrefl a h
    · omega⟩

instance (K : SimpleGraph V) [DecidableRel K.Adj] (u v : ι → V) (m : ι → ℕ) :
    DecidableRel (subdivG K u v m).Adj := fun x y =>
  match x, y with
  | .inl a, .inl b => inferInstanceAs (Decidable (K.Adj a b))
  | .inl a, .inr w => inferInstanceAs (Decidable (EndAdj u v m a w))
  | .inr w, .inl a => inferInstanceAs (Decidable (EndAdj u v m a w))
  | .inr w, .inr w' => inferInstanceAs
      (Decidable (w.1 = w'.1 ∧ (w.2.val + 1 = w'.2.val ∨ w'.2.val + 1 = w.2.val)))

/-- The path condition of path `i`. -/
def SubOK (u v : ι → V) (m : ι → ℕ) (φ : V → ℕ) (g : (Σ i : ι, Fin (m i + 1)) → ℕ) (i : ι) :
    Prop :=
  g ⟨i, 0⟩ ≠ φ (u i) ∧ g ⟨i, Fin.last _⟩ ≠ φ (v i) ∧
    ∀ j : Fin (m i), g ⟨i, j.castSucc⟩ ≠ g ⟨i, j.succ⟩

instance (u v : ι → V) (m : ι → ℕ) (φ : V → ℕ) (g : (Σ i : ι, Fin (m i + 1)) → ℕ) (i : ι) :
    Decidable (SubOK u v m φ g i) := by
  unfold SubOK; infer_instance

theorem subdivG_proper_iff (K : SimpleGraph V) (u v : ι → V) (m : ι → ℕ) (φ : V → ℕ)
    (g : (Σ i : ι, Fin (m i + 1)) → ℕ) :
    (subdivG K u v m).IsProperColoring (Sum.elim φ g) ↔
      K.IsProperColoring φ ∧ ∀ i, SubOK u v m φ g i := by
  constructor
  · intro hf
    refine ⟨fun a b hab => hf (v := .inl a) (w := .inl b) hab, fun i => ?_⟩
    refine ⟨fun h => hf (v := .inl (u i)) (w := .inr ⟨i, 0⟩) (Or.inl ⟨rfl, rfl⟩)
        (by simpa using h.symm),
      fun h => hf (v := .inl (v i)) (w := .inr ⟨i, Fin.last _⟩) (Or.inr ⟨rfl, rfl⟩)
        (by simpa using h.symm), fun j h => ?_⟩
    exact hf (v := .inr ⟨i, j.castSucc⟩) (w := .inr ⟨i, j.succ⟩) ⟨rfl, Or.inl (by simp)⟩
      (by simpa using h)
  · rintro ⟨hK, h⟩ x y hxy
    rcases x with a | ⟨i, j⟩ <;> rcases y with b | ⟨i', j'⟩
    · exact hK hxy
    · rcases hxy with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · have hj' : j' = 0 := hj
        rw [hj']
        exact fun e => (h i').1 (by simpa using e.symm)
      · have hj' : j' = Fin.last _ := hj
        rw [hj']
        exact fun e => (h i').2.1 (by simpa using e.symm)
    · rcases hxy with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · have hj' : j = 0 := hj
        rw [hj']
        exact fun e => (h i).1 (by simpa using e)
      · have hj' : j = Fin.last _ := hj
        rw [hj']
        exact fun e => (h i).2.1 (by simpa using e)
    · obtain ⟨hii, hjj⟩ := hxy
      simp only at hii
      subst hii
      rcases hjj with hj | hj
      · have hlt : j.val < m i := by
          have h2 : j'.val < m i + 1 := j'.isLt
          have h3 : j.val + 1 = j'.val := hj
          omega
        have e1 : j = (⟨j.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j' = (⟨j.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact (h i).2.2 _
      · have hlt : j'.val < m i := by
          have h2 : j.val < m i + 1 := j.isLt
          have h3 : j'.val + 1 = j.val := hj
          omega
        have e1 : j' = (⟨j'.val, hlt⟩ : Fin (m i)).castSucc := Fin.ext rfl
        have e2 : j = (⟨j'.val, hlt⟩ : Fin (m i)).succ := Fin.ext (by simp [hj])
        rw [e1, e2]
        exact fun e => (h i).2.2 _ e.symm

/-- The lists of path `i`. -/
abbrev sL (m : ι → ℕ) (L : SubV V ι m → Finset ℕ) (i : ι) : Fin (m i + 1) → Finset ℕ :=
  fun j => L (.inr ⟨i, j⟩)

/-- The weights of path `i`. -/
abbrev sω (m : ι → ℕ) (ω : SubV V ι m → ℕ → ℝ) (i : ι) : Fin (m i + 1) → ℕ → ℝ :=
  fun j => ω (.inr ⟨i, j⟩)

variable (K : SimpleGraph V) [DecidableRel K.Adj] (u v : ι → V) (m : ι → ℕ)

/-- **The weighted count of `subdivG K u v m`.** -/
theorem wZ_subdivG (L : SubV V ι m → Finset ℕ) (ω : SubV V ι m → ℕ → ℝ) :
    wZ (subdivG K u v m) L ω = ∑ φ ∈ K.colorings (fun a => L (.inl a)),
      (∏ a, ω (.inl a) (φ a)) * ∏ i, pathW (m i) (sL m L i) (sω m ω i) (φ (u i)) (φ (v i)) := by
  rw [wZ, SimpleGraph.colorings, Finset.sum_filter, sum_piFinset_sum, SimpleGraph.colorings,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hφ : K.IsProperColoring φ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hφ)]
    simp_rw [← sum_pathCols, Finset.prod_univ_sum, Finset.mul_sum]
    have hc : ∀ s, (subdivG K u v m).IsProperColoring (Sum.elim φ s) ↔
        ∀ i, SubOK u v m φ s i := fun s => by
      rw [subdivG_proper_iff]; exact and_iff_right hφ
    rw [Finset.sum_congr rfl fun s _ => ite_congr (propext (hc s)) (fun _ => rfl) (fun _ => rfl),
      ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun g i j => g ⟨i, j⟩) (fun p w => p w.1 w.2) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      rw [mem_filter, Fintype.mem_piFinset] at hg
      rw [Fintype.mem_piFinset]
      intro i
      simp only [pathCols, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun j => hg.1 _, (hg.2 i).1, (hg.2 i).2.1, (hg.2 i).2.2⟩
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      rw [mem_filter, Fintype.mem_piFinset]
      refine ⟨fun w => ?_, fun i => ?_⟩
      · have := hp w.1
        simp only [pathCols, mem_filter, Fintype.mem_piFinset] at this
        exact this.1 w.2
      · have := hp i
        simp only [pathCols, mem_filter, Fintype.mem_piFinset] at this
        exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
    · intro g _; rfl
    · intro p _; rfl
    · intro g _
      rw [Fintype.prod_sum_type, Fintype.prod_sigma]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hφ)]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [ite_eq_right_of_eq_false _ _
      (eq_false fun h => hφ ((subdivG_proper_iff K u v m φ g).mp h).1)]

/-- **The constant count of `subdivG K u v m`.** -/
theorem colConst_subdivG {k : ℕ} (hk : 2 ≤ k) :
    ((subdivG K u v m).colConst k : ℝ) =
      coreP K k u v (fun i => pD k (m i)) (fun i => pA k (m i)) := by
  rw [SimpleGraph.colConst, ← wZ_one, wZ_subdivG]
  simp only [SimpleGraph.constList, Finset.prod_const_one, one_mul]
  unfold coreP
  refine Finset.sum_congr rfl fun φ hφ => ?_
  have hr := (SimpleGraph.mem_colorings_iff.mp hφ).1
  unfold coreW
  refine Finset.prod_congr rfl fun i _ => ?_
  exact pathW_const hk (m i) (hr (u i)) (hr (v i))

theorem prod_subV (F : SubV V ι m → ℝ) :
    ∏ x, F x = (∏ a, F (.inl a)) * ∏ i, ∏ j, F (.inr ⟨i, j⟩) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]

/-- **Theorem B^ch for `subdivG`**: the weighted ECC inequality for one list assignment, from a
labelling of the core that is consistent on the kept edges and the strip inequalities of the
paths at the core ratios. -/
theorem transport_subdivG {k : ℕ} (hk : 3 ≤ k)
    (hNe : ∀ i, 0 < coreNe K k u v (fun i => pD k (m i)) (fun i => pA k (m i)) i)
    (L : SubV V ι m → Finset ℕ) (hL : ∀ x, (L x).card = k) (ω : SubV V ι m → ℕ → ℝ)
    (hω : ∀ x, ∀ c ∈ L x, 0 < ω x c)
    (ℓ : V → ℕ → ℕ) (hℓ : ∀ a, Set.BijOn (ℓ a) (L (.inl a) : Set ℕ) (range k : Set ℕ))
    (hcons : ∀ a b, K.Adj a b → ∀ c ∈ L (.inl a), c ∈ L (.inl b) → ℓ a c = ℓ b c)
    (τ : ι → ℕ → ℕ)
    (hτ : ∀ i, ∀ c ∈ L (.inl (u i)), τ i c ∈ L (.inl (v i)) ∧ ℓ (v i) (τ i c) = ℓ (u i) c)
    (hSI : ∀ i, SI k (coreRatio K k u v (fun i => pD k (m i)) (fun i => pA k (m i)) i)
      (L (.inl (u i))) (L (.inl (v i))) (τ i) (pathW (m i) (sL m L i) (sω m ω i))
      (pD k (m i)) (pA k (m i)) (∏ j, gmean (sL m L i j) (sω m ω i j))) :
    ((subdivG K u v m).colConst k : ℝ) * ∏ x, gmean (L x) (ω x) ≤ wZ (subdivG K u v m) L ω := by
  rw [colConst_subdivG K u v m (by omega), wZ_subdivG, prod_subV, ← mul_assoc]
  exact transport (by omega) u v _ _ (fun i => pD_pos hk _) (fun i => pA_pos hk _) hNe
    (fun a => L (.inl a)) (fun a => hL _) (fun a => ω (.inl a)) (fun a => hω _)
    (fun i => pathW (m i) (sL m L i) (sω m ω i))
    (fun i c _ d _ => pathW_pos hk _ _ _ (fun j => hL _) (fun j => hω _) c d)
    (fun i => ∏ j, gmean (sL m L i j) (sω m ω i j))
    (fun i => Finset.prod_pos fun j _ => gmean_pos _ _) ℓ hℓ hcons τ hτ hSI

end Subdiv

end Outerplanar.Wecc
