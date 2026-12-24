/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.Main

/-!
# Classes closed under topological minors

`IsTopMinor H G`: `G` contains a subdivision of `H`, given by distinct branch vertices and paths of
`G` for the edges of `H`, which meet only in branch vertices.

* `isTopMinor_K2t_iff`: for `K₂,ₜ` this is the certificate `HasTopK2t`.
* `topMinorClosed_tfae`, `topMinorClosed_iff`: **a class of finite graphs closed under topological
  minors is `k`-ECC for all large `k`, uniformly over the class, if and only if it excludes some
  `K₂,ₜ` as a topological minor**. The same holds for weighted `k`-ECC, and `k`-ECC at a single
  `k ≥ 2` already suffices.

* `wecc_of_not_isTopMinor`, `wecc_of_not_isMinor`: a graph without `K₂,ₜ` as a topological minor, or as
  a minor, is weighted `k`-ECC for every `k ≥ (2688000000 * (t + 1)) ^ 2`.

## Provenance

See `Main.lean`. Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

/-- `G` contains a subdivision of `H`: branch vertices `f w` and a path for every edge. A path
contains no branch vertex except its ends, and the paths of different edges meet only in branch
vertices. (The paths chosen for the two orientations of an edge may differ; one of them can be
discarded.) -/
def IsTopMinor {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (p : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), Function.Injective f ∧
    (∀ w w' h, (p w w' h).IsPath) ∧
    (∀ w w' h u, f u ∈ (p w w' h).support → u = w ∨ u = w') ∧
    ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
      ∀ x ∈ (p w₁ w₁' h₁).support, x ∈ (p w₂ w₂' h₂).support → ∃ u, x = f u

/-- The support of a walk is connected. -/
theorem isConn_support {u v : V} (p : G.Walk u v) : IsConn G {x | x ∈ p.support} := by
  induction p with
  | nil => simpa using isConn_singleton G _
  | @cons u w v h p ih =>
    have := isConn_union (isConn_singleton G u) ih (Set.mem_singleton u) (p.start_mem_support) h
    convert this using 1
    ext x; simp

/-- A path from `a` to `r` without its first vertex. -/
theorem exists_tail {a r : V} (p : G.Walk a r) (hp : p.IsPath) (har : a ≠ r) :
    ∃ Y : Set V, IsConn G Y ∧ r ∈ Y ∧ a ∉ Y ∧ Attached G a Y ∧ ∀ x ∈ Y, x ∈ p.support := by
  cases p with
  | nil => exact absurd rfl har
  | @cons _ w _ h p =>
    have h1 := (Walk.cons_isPath_iff h p).mp hp
    exact ⟨{x | x ∈ p.support}, isConn_support p, p.end_mem_support, h1.2,
      ⟨w, p.start_mem_support, h⟩, fun x hx => by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx⟩

theorem HasTopK2t.of_isTopMinor
    (h : IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G) : HasTopK2t G t := by
  obtain ⟨f, p, hf, hp, hb, hd⟩ := h
  have ad : ∀ c i, (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inl c) (.inr i) := by simp
  have hY := fun c i => exists_tail (p (.inl c) (.inr i) (ad c i)) (hp _ _ _)
    (fun e => by simpa using hf e)
  choose Y cY rY nY aY sY using hY
  have hab : f (.inl 0) ≠ f (.inl 1) := fun e => by simpa using hf e
  -- the only branch vertex in `Y c i` is the one of `i`
  have hbr : ∀ c i u, f u ∈ Y c i → u = .inr i := fun c i u hu =>
    (hb _ _ _ u (sY c i _ hu)).resolve_left fun e => nY c i (e ▸ hu)
  have hdis : ∀ c c' i j, i ≠ j → ∀ x ∈ Y c i, x ∉ Y c' j := by
    intro c c' i j hij x hx hx'
    obtain ⟨u, rfl⟩ := hd _ _ (ad c i) _ _ (ad c' j) (by simp [hij]) x (sY _ _ _ hx) (sY _ _ _ hx')
    have := (hbr c i u hx).symm.trans (hbr c' j u hx')
    exact hij (by simpa using this)
  refine ⟨f (.inl 0), f (.inl 1), fun i => Y 0 i ∪ Y 1 i, hab, ?_, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx') <;> exact hdis _ _ i j hij x hx hx'
  · rintro (h | h)
    · exact nY 0 i h
    · simpa using hbr _ _ _ h
  · rintro (h | h)
    · simpa using hbr _ _ _ h
    · exact nY 1 i h
  · refine isConn_of_base (Or.inl (rY 0 i)) ?_
    rintro x (hx | hx)
    · exact reflTransGen_mono Set.subset_union_left (cY 0 i _ (rY 0 i) x hx)
    · exact reflTransGen_mono Set.subset_union_right (cY 1 i _ (rY 1 i) x hx)
  · obtain ⟨x, hx, h⟩ := aY 0 i; exact ⟨x, Or.inl hx, h⟩
  · obtain ⟨x, hx, h⟩ := aY 1 i; exact ⟨x, Or.inr hx, h⟩

/-- The certificate gives a subdivision. -/
theorem HasTopK2t.isTopMinor (h : HasTopK2t G t) :
    IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  classical
  obtain ⟨a, b, X, hab, hd, hx⟩ := h
  choose r hrX har using fun i => (hx i).2.2.2.1
  have hdis : ∀ i j x, x ∈ X i → x ∈ X j → i = j := fun i j x h1 h2 => by
    by_contra hne; exact Set.disjoint_left.mp (hd i j hne) h1 h2
  let f : Fin 2 ⊕ Fin t → V := Sum.elim ![a, b] r
  -- the vertices allowed on the path of an edge
  let Z : Fin 2 ⊕ Fin t → Fin 2 ⊕ Fin t → Set V := fun w w' => match w, w' with
    | .inl c, .inr i => if c = 0 then {a, r i} else insert b (X i)
    | .inr i, .inl c => if c = 0 then {a, r i} else insert b (X i)
    | _, _ => ∅
  have hZs : ∀ w w', Z w w' = Z w' w := by rintro (c | i) (c' | j) <;> rfl
  have sw : ∀ w w' x, x ∈ Z w w' → x ∈ Z w' w := fun w w' x h => by rw [hZs]; exact h
  have h0 : ∀ (c : Fin 2) i, ∃ p : G.Walk (f (.inl c)) (f (.inr i)), p.IsPath ∧
      ∀ x ∈ p.support, x ∈ Z (.inl c) (.inr i) := by
    intro c i
    have e0 : ∃ p : G.Walk a (r i), p.IsPath ∧ ∀ x ∈ p.support, x = a ∨ x = r i := by
      refine ⟨Walk.cons (har i) Walk.nil, ?_, fun x hx => by simpa using hx⟩
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simpa using (har i).ne⟩
    have e1 : ∃ p : G.Walk b (r i), p.IsPath ∧ ∀ x ∈ p.support, x = b ∨ x ∈ X i := by
      obtain ⟨y, hy, hby⟩ := (hx i).2.2.2.2
      obtain ⟨p, hp⟩ := (hx i).2.2.1.walk hy (hrX i)
      refine ⟨Walk.cons hby p.bypass, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        exact ⟨p.bypass_isPath, fun h => (hx i).2.1 (hp _ (p.support_bypass_subset_support h))⟩
      · intro x hx'
        rw [Walk.support_cons, List.mem_cons] at hx'
        exact hx'.imp id fun h => hp _ (p.support_bypass_subset_support h)
    fin_cases c
    · exact e0
    · exact e1
  have h1 : ∀ w w', (completeBipartiteGraph (Fin 2) (Fin t)).Adj w w' →
      ∃ p : G.Walk (f w) (f w'), p.IsPath ∧ ∀ x ∈ p.support, x ∈ Z w w' := by
    rintro (c | i) (c' | j) h
    · simp at h
    · exact h0 c j
    · obtain ⟨p, hp, hZ⟩ := h0 c' i
      exact ⟨p.reverse, hp.reverse, fun x hx => hZ x (by simpa using hx)⟩
    · simp at h
  choose p hp hZ using h1
  -- branch vertices on the paths
  have hbr : ∀ (c : Fin 2) i u, f u ∈ Z (.inl c) (.inr i) → u = .inl c ∨ u = .inr i := by
    intro c i u hu
    have ha := (hx i).1
    have hb := (hx i).2.1
    rcases u with d | j
    · left
      fin_cases c <;> fin_cases d
      · rfl
      · rcases hu with h | h
        · exact absurd h hab.symm
        · have h' : b = r i := h
          exact absurd (h'.symm ▸ hrX i) hb
      · rcases hu with h | h
        · exact absurd h hab
        · exact absurd h ha
      · rfl
    · right
      fin_cases c
      · rcases hu with h | h
        · exact absurd h (har j).ne'
        · have h' : r j = r i := h
          exact congrArg _ (hdis j i (r j) (hrX j) (h'.symm ▸ hrX i))
      · rcases hu with h | h
        · exact absurd ((h : r j = b) ▸ hrX j) (hx j).2.1
        · exact congrArg _ (hdis j i (r j) (hrX j) h)
  have hcom : ∀ (c c' : Fin 2) i j x, (c, i) ≠ (c', j) → x ∈ Z (.inl c) (.inr i) →
      x ∈ Z (.inl c') (.inr j) → ∃ u, x = f u := by
    intro c c' i j x hne h1 h2
    fin_cases c <;> fin_cases c'
    · rcases h1 with h1 | h1
      · exact ⟨.inl 0, h1⟩
      · exact ⟨.inr i, h1⟩
    · rcases h1 with h1 | h1
      · exact ⟨.inl 0, h1⟩
      · exact ⟨.inr i, h1⟩
    · rcases h2 with h2 | h2
      · exact ⟨.inl 0, h2⟩
      · exact ⟨.inr j, h2⟩
    · rcases h1 with h1 | h1
      · exact ⟨.inl 1, h1⟩
      · rcases h2 with h2 | h2
        · exact ⟨.inl 1, h2⟩
        · exact absurd (by rw [hdis i j x h1 h2]) hne
  refine ⟨f, p, ?_, hp, ?_, ?_⟩
  · have hr : ∀ i, r i ≠ a ∧ r i ≠ b := fun i =>
      ⟨(har i).ne', fun e => (hx i).2.1 (e ▸ hrX i)⟩
    rintro (c | i) (c' | j) e
    · fin_cases c <;> fin_cases c'
      · rfl
      · exact absurd e hab
      · exact absurd e hab.symm
      · rfl
    · fin_cases c
      · exact absurd e.symm (hr j).1
      · exact absurd e.symm (hr j).2
    · fin_cases c'
      · exact absurd e (hr i).1
      · exact absurd e (hr i).2
    · have e' : r i = r j := e
      exact congrArg _ (hdis i j (r i) (hrX i) (e'.symm ▸ hrX j))
  · rintro (c | i) (c' | j) h u hu
    · simp at h
    · exact hbr c j u (hZ _ _ h _ hu)
    · exact (hbr c' i u (sw (.inr i) (.inl c') _ (hZ _ _ h _ hu))).symm
    · simp at h
  · rintro (c | i) (c' | j) h (d | i') (d' | j') h' hne x hx1 hx2
    all_goals try (simp at h; done)
    all_goals try (simp at h'; done)
    · refine hcom c d j j' x (fun e => hne ?_) (hZ _ _ h _ hx1) (hZ _ _ h' _ hx2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
    · refine hcom c d' j i' x (fun e => hne ?_) (hZ _ _ h _ hx1)
        (sw (.inr i') (.inl d') _ (hZ _ _ h' _ hx2))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact Sym2.eq_swap
    · refine hcom c' d i j' x (fun e => hne ?_) (sw (.inr i) (.inl c') _ (hZ _ _ h _ hx1))
        (hZ _ _ h' _ hx2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact Sym2.eq_swap
    · refine hcom c' d' i i' x (fun e => hne ?_) (sw (.inr i) (.inl c') _ (hZ _ _ h _ hx1))
        (sw (.inr i') (.inl d') _ (hZ _ _ h' _ hx2))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl

/-- **Subdivisions of `K₂,ₜ` and the certificate are the same.** -/
theorem isTopMinor_K2t_iff :
    IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G ↔ HasTopK2t G t :=
  ⟨HasTopK2t.of_isTopMinor, HasTopK2t.isTopMinor⟩

variable {C : ∀ {V : Type}, SimpleGraph V → Prop}

/-- **A quadratic threshold.** A finite graph without `K₂,ₜ` as a topological minor is weighted `k`-ECC for
every `k ≥ (2688000000 * (t + 1)) ^ 2`. -/
theorem wecc_of_not_isTopMinor [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : (2688000000 * (t + 1)) ^ 2 ≤ k) : WECC G k := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have : NeZero k := ⟨hk0.ne'⟩
  refine wecc_of_not_top (fun hG => h hG.isTopMinor) ?_
  have h1 : 336 * topC t = 2688000000 * ((t : ℝ) + 1) := by unfold topC; ring
  rw [h1]
  exact_mod_cast hk

/-- The same for ordinary minors. This improves `dichK t` in `wecc_of_not_K2t`. -/
theorem wecc_of_not_isMinor [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    (hk : (2688000000 * (t + 1)) ^ 2 ≤ k) : WECC G k :=
  wecc_of_not_isTopMinor (fun hG => h (HasTopK2t.of_isTopMinor hG).isMinor) hk

/-- Finite graphs of the class have their finite topological minors in the class. -/
def TopMinorClosed (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    C G → IsTopMinor H G → C H

theorem TopMinorClosed.extracts (hc : TopMinorClosed C) : ExtractsK2t C :=
  fun hG h => hc hG h.isTopMinor

/-- **The classification of classes closed under topological minors.** -/
theorem topMinorClosed_tfae (hc : TopMinorClosed C) :
    List.TFAE [∃ k₀, ∀ k ≥ k₀, ClassECCAt C k, ∃ k ≥ 2, ClassECCAt C k,
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G,
      ∃ k₀, ∀ k ≥ k₀, ClassWECCAt C k] := by
  have h := top_uniform_tfae hc.extracts
  have key : ExcludesTopK2t C ↔ ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
      ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G :=
    ⟨fun ⟨t, ht⟩ => ⟨t, fun hG hm => ht hG (.of_isTopMinor hm)⟩,
      fun ⟨t, ht⟩ => ⟨t, fun hG hm => ht hG hm.isTopMinor⟩⟩
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := (h.out 1 3).trans key
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_finish

/-- **A class of finite graphs closed under topological minors is uniformly `k`-ECC for all large
`k` if and only if it excludes some `K₂,ₜ` as a topological minor.** -/
theorem topMinorClosed_iff (hc : TopMinorClosed C) :
    (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsTopMinor (completeBipartiteGraph (Fin 2) (Fin t)) G :=
  (topMinorClosed_tfae hc).out 1 3

end Outerplanar.Wecc.Dichotomy

#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_isTopMinor
#print axioms Outerplanar.Wecc.Dichotomy.wecc_of_not_isMinor
#print axioms Outerplanar.Wecc.Dichotomy.topMinorClosed_tfae
#print axioms Outerplanar.Wecc.Dichotomy.topMinorClosed_iff
