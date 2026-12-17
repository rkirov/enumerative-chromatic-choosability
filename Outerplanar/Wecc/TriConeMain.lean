/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.TriCone
import Outerplanar.Wecc.StartBlock
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Theorem A for arbitrary graphs; wheels, `G⁺_{n,r,s}` and `K₅ − e`

* `wecc_of_conedPaths` — **Theorem A** for a graph on any vertex type: if the vertices are a
  triangle `x 0, x 1, x 2` and paths `u ⟨i, 0⟩ – … – u ⟨i, m i⟩` with no other edges, every vertex
  of path `i` adjacent to `x (e i 0)`, its first vertex to `x (e i 1)` and its last vertex to
  `x (e i 2)`, then the graph is weighted `k`-ECC for every `k ≥ 4`;
* `wecc_wheelGraph` — the wheel `wheelGraph n` (a hub joined to every vertex of Mathlib's
  `cycleGraph n`) is weighted `k`-ECC for `n ≥ 3`, `k ≥ 4`;
* `wecc_gPlus` — the graph `G⁺_{n,r,s}` with `r + s = n − 1`, `r, s ≥ 2` (a spine `v₁ … vₙ`,
  `v₁ ~ v_{s+1}, …, v_n`, `vₙ ~ v₂, …, v_{s+1}`) is weighted `k`-ECC for `k ≥ 4`;
* `wecc_K5e` — `K₅` minus an edge (`= G⁺_{5,2,2}`) is weighted `k`-ECC for `k ≥ 4`;
* `wecc_of_tcG_core` — graphs built from a copy of `tcG m e` by pendant vertices, ears on edges,
  hanging cliques and hanging weighted-ECC blocks (`wecc_of_core`) are weighted `k`-ECC, `k ≥ 4`.

All of them are `k`-ECC by `WECC.eccAt`.

## Provenance

`ai_research_notes/k24free/FABLE_CASE3.md`, §3 (Theorem A, Corollary A), refereed in
`ai_research_notes/k24free/REFEREE_CASE3.md`, §2.1–§2.2 (2026-11 AI research collaboration on this
repository). The graphs `G⁺_{n,r,s}` are those of Ellingham–Marshall–Ozeki–Tsuchiya
(arXiv 1409.4632, Theorem 3.6), with the adjacency of `REFEREE_CASE3.md`, §2.2.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Outerplanar.Wecc

open Finset SimpleGraph

/-! ### Theorem A for an arbitrary graph -/

/-- **Theorem A.** A graph whose vertices are a triangle and a family of paths, each coned over
the triangle, is weighted `k`-ECC for every `k ≥ 4`. -/
theorem wecc_of_conedPaths {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (e : ι → Equiv.Perm (Fin 3)) (x : Fin 3 → V) (u : (Σ i : ι, Fin (m i + 1)) → V)
    (hbij : Function.Bijective (Sum.elim x u))
    (hxx : ∀ a b, G.Adj (x a) (x b) ↔ a ≠ b)
    (hxu : ∀ a v, G.Adj (x a) (u v) ↔
      a = e v.1 0 ∨ (a = e v.1 1 ∧ v.2 = 0) ∨ (a = e v.1 2 ∧ v.2 = Fin.last _))
    (huu : ∀ v w, G.Adj (u v) (u w) ↔ v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val))
    {k : ℕ} (hk : 4 ≤ k) : WECC G k := by
  have φ : tcG m e ≃g G :=
    { toEquiv := Equiv.ofBijective _ hbij
      map_rel_iff' := by
        intro v w
        simp only [Equiv.ofBijective_apply]
        rcases v with a | v <;> rcases w with b | w
        · exact hxx a b
        · exact hxu a w
        · exact G.adj_comm _ _ |>.trans (hxu b v)
        · exact huu v w }
  exact (wecc_tcG m e hk).iso φ

/-! ### Wheels -/

/-- Mathlib's cycle adjacency in terms of values. -/
theorem cycleGraph_adj_val {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    (cycleGraph N).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = N) ∨ (j.val = 0 ∧ i.val + 1 = N) := by
  rw [cycleGraph_adj']
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy i j with h | rfl | h
  · have h' := Fin.lt_def.mp h
    rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    omega
  · rw [Fin.coe_sub_iff_le.mpr le_rfl]
    omega
  · have h' := Fin.lt_def.mp h
    rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    omega

/-- The adjacency of the wheel. -/
def wheelAdj (n : ℕ) : Option (Fin n) → Option (Fin n) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some i, some j => (cycleGraph n).Adj i j

/-- **The wheel** with `n` rim vertices: a hub `none` joined to every vertex of `cycleGraph n`. -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj := wheelAdj n
  symm := ⟨by
    intro v w h
    rcases v with _ | i <;> rcases w with _ | j <;> simp only [wheelAdj] at h ⊢
    exact h.symm⟩
  loopless := ⟨by
    intro v h
    rcases v with _ | i <;> simp only [wheelAdj] at h
    exact (cycleGraph n).loopless.irrefl i h⟩

instance (n : ℕ) : DecidableRel (wheelGraph n).Adj := fun v w =>
  match v, w with
  | none, none => isFalse id
  | none, some _ => isTrue trivial
  | some _, none => isTrue trivial
  | some i, some j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))

/-- **Wheels are weighted `k`-ECC** for every `k ≥ 4`. -/
theorem wecc_wheelGraph {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 4 ≤ k) : WECC (wheelGraph n) k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  have hadj := cycleGraph_adj_val (N := n + 3) (by omega)
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine wecc_of_conedPaths (wheelGraph (n + 3)) (ι := Unit) (fun _ => n)
    (fun _ => Equiv.swap 1 2) ![none, some ⟨0, by omega⟩, some ⟨1, by omega⟩]
    (fun v => some ⟨v.2.val + 2, by omega⟩) ⟨?_, ?_⟩ ?_ ?_ ?_ hk
  · rintro (a | ⟨⟨⟩, j⟩) (b | ⟨⟨⟩, j'⟩) h
    · fin_cases a <;> fin_cases b <;> simp at h ⊢
    · fin_cases a <;> simp at h
    · fin_cases b <;> simp at h
    · simp only [Sum.elim_inr, Option.some.injEq, Fin.mk.injEq] at h
      have : j = j' := Fin.ext (by omega)
      rw [this]
  · rintro (_ | ⟨i, hi⟩)
    · exact ⟨.inl 0, rfl⟩
    · by_cases h0 : i = 0
      · subst h0; exact ⟨.inl 1, rfl⟩
      by_cases h1 : i = 1
      · subst h1; exact ⟨.inl 2, rfl⟩
      · refine ⟨.inr ⟨(), ⟨i - 2, by omega⟩⟩, ?_⟩
        simp only [Sum.elim_inr, Option.some.injEq, Fin.mk.injEq]
        omega
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [wheelGraph, wheelAdj, hadj]
  · intro a v
    obtain ⟨⟨⟩, j⟩ := v
    have hjl : (j = Fin.last n ↔ j.val = n) := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    have hj0 : (j = 0 ↔ j.val = 0) := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
    rw [hjl, hj0]
    fin_cases a
    · exact iff_of_true trivial (Or.inl (by decide))
    · change (cycleGraph (n + 3)).Adj ⟨0, by omega⟩ ⟨j.val + 2, by omega⟩ ↔ _
      rw [hadj]
      simp only [s0, s1, s2]
      have e1 : ¬ ((1 : Fin 3) = 0) := by decide
      have e2 : ¬ ((1 : Fin 3) = 2) := by decide
      simp only [Fin.mk_one, e1, e2, false_or, false_and, true_and]
      omega
    · change (cycleGraph (n + 3)).Adj ⟨1, by omega⟩ ⟨j.val + 2, by omega⟩ ↔ _
      rw [hadj]
      simp only [s0, s1, s2]
      have e1 : ¬ ((⟨2, by decide⟩ : Fin 3) = 0) := by decide
      have e2 : ¬ ((⟨2, by decide⟩ : Fin 3) = 1) := by decide
      have e3 : ((⟨2, by decide⟩ : Fin 3) = 2) := by decide
      simp only [e1, e2, e3, false_or, or_false, false_and, true_and]
      omega
  · intro v w
    obtain ⟨⟨⟩, j⟩ := v
    obtain ⟨⟨⟩, j'⟩ := w
    simp only [wheelGraph, wheelAdj, hadj, true_and]
    omega

/-- Wheels are `k`-ECC for every `k ≥ 4`. -/
theorem ecc_wheelGraph {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 4 ≤ k) : (wheelGraph n).ECCAt k :=
  (wecc_wheelGraph hn hk).eccAt

/-! ### `G⁺_{n,r,s}` with `r + s = n − 1`, and `K₅ − e` -/

/-- The relation generating `G⁺_{n,r,s}`, `n = r + s + 1`, on the spine `v₁ … vₙ` numbered
`0, …, r + s`: spine edges, `v₁ ~ v_{s+1}, …, vₙ` and `vₙ ~ v₂, …, v_{s+1}`. -/
def gPlusRel (r s : ℕ) (i j : Fin (r + s + 1)) : Prop :=
  i.val + 1 = j.val ∨ (i.val = 0 ∧ s ≤ j.val) ∨ (j.val = r + s ∧ 1 ≤ i.val ∧ i.val ≤ s)

/-- **`G⁺_{n,r,s}` with `n = r + s + 1`** (Ellingham–Marshall–Ozeki–Tsuchiya): the spine
`v₁ – v₂ – … – vₙ`, the fan `v₁ ~ v_{s+1}, …, v_{n−1}` of `r` edges, the fan
`vₙ ~ v₂, …, v_{s+1}` of `s` edges, and the edge `v₁vₙ`. -/
def gPlus (r s : ℕ) : SimpleGraph (Fin (r + s + 1)) := SimpleGraph.fromRel (gPlusRel r s)

instance (r s : ℕ) : DecidableRel (gPlusRel r s) := fun i j => by
  unfold gPlusRel; infer_instance

instance (r s : ℕ) : DecidableRel (gPlus r s).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ (gPlusRel r s i j ∨ gPlusRel r s j i))
    (SimpleGraph.fromRel_adj _ _ _).symm

theorem gPlus_adj (r s : ℕ) (i j : Fin (r + s + 1)) :
    (gPlus r s).Adj i j ↔ i.val ≠ j.val ∧
      (i.val + 1 = j.val ∨ (i.val = 0 ∧ s ≤ j.val) ∨ (j.val = r + s ∧ 1 ≤ i.val ∧ i.val ≤ s) ∨
        j.val + 1 = i.val ∨ (j.val = 0 ∧ s ≤ i.val) ∨ (i.val = r + s ∧ 1 ≤ j.val ∧ j.val ≤ s)) := by
  rw [gPlus, SimpleGraph.fromRel_adj, gPlusRel, gPlusRel, Fin.ne_iff_vne]
  tauto

/-- **`G⁺_{n,r,s}` with `r + s = n − 1`, `r, s ≥ 2`, is weighted `k`-ECC** for every `k ≥ 4`: the
triangle `v₁ vₙ v_{s+1}` has two coned paths, `v₂ … v_s` (hub `vₙ`) and `v_{s+2} … v_{n−1}`
(hub `v₁`). -/
theorem wecc_gPlus {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {k : ℕ} (hk : 4 ≤ k) :
    WECC (gPlus r s) k := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  have hadj := gPlus_adj (r + 2) (s + 2)
  set m : Fin 2 → ℕ := ![s, r] with hm
  have hm0 : m 0 = s := rfl
  have hm1 : m 1 = r := rfl
  -- the paths
  set u : (Σ i : Fin 2, Fin (m i + 1)) → Fin (r + 2 + (s + 2) + 1) := fun v =>
    ⟨if v.1 = 0 then v.2.val + 1 else s + 3 + v.2.val, by
      obtain ⟨i, j⟩ := v
      have := j.isLt
      fin_cases i <;> simp [hm0, hm1] at this ⊢ <;> omega⟩ with hu
  have hu0 : ∀ j : Fin (m 0 + 1), (u ⟨0, j⟩).val = j.val + 1 := fun j => by simp [hu]
  have hu1 : ∀ j : Fin (m 1 + 1), (u ⟨1, j⟩).val = s + 3 + j.val := fun j => by simp [hu]
  set x : Fin 3 → Fin (r + 2 + (s + 2) + 1) := ![⟨0, by omega⟩, ⟨r + s + 4, by omega⟩,
    ⟨s + 2, by omega⟩] with hx
  have hx0 : ∀ h, (x ⟨0, h⟩).val = 0 := fun _ => rfl
  have hx1 : ∀ h, (x ⟨1, h⟩).val = r + s + 4 := fun _ => rfl
  have hx2 : ∀ h, (x ⟨2, h⟩).val = s + 2 := fun _ => rfl
  have hx0' : (x 0).val = 0 := rfl
  have hx1' : (x 1).val = r + s + 4 := rfl
  have hx2' : (x 2).val = s + 2 := rfl
  have he0 : ∀ h, (![Equiv.swap 0 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3)) ⟨0, h⟩
    = Equiv.swap 0 1 := fun _ => rfl
  have he1 : ∀ h, (![Equiv.swap 0 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3)) ⟨1, h⟩
    = Equiv.swap 1 2 := fun _ => rfl
  have hu0' : ∀ h (j : Fin (m ⟨0, h⟩ + 1)), (u ⟨⟨0, h⟩, j⟩).val = j.val + 1 := fun _ j => hu0 j
  have hu1' : ∀ h (j : Fin (m ⟨1, h⟩ + 1)), (u ⟨⟨1, h⟩, j⟩).val = s + 3 + j.val := fun _ j => hu1 j
  have t01 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have t11 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have t21 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have t02 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have t12 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have t22 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have v0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hm0' : ∀ h, m ⟨0, h⟩ = s := fun _ => rfl
  have hm1' : ∀ h, m ⟨1, h⟩ = r := fun _ => rfl
  refine wecc_of_conedPaths (gPlus (r + 2) (s + 2)) m ![Equiv.swap 0 1, Equiv.swap 1 2] x u
    ⟨?_, ?_⟩ ?_ ?_ ?_ hk
  · rintro (⟨_ | _ | _ | a, ha⟩ | ⟨⟨_ | _ | i, hi⟩, j⟩)
      (⟨_ | _ | _ | b, hb⟩ | ⟨⟨_ | _ | i', hi'⟩, j'⟩) h <;>
      first
      | omega
      | rfl
      | (have h' := congrArg Fin.val h
         have h1 := j.isLt
         have h2 := j'.isLt
         simp only [Sum.elim_inl, Sum.elim_inr, hx0, hx1, hx2, hu0', hu1', hm0', hm1'] at h' h1 h2
         first
         | omega
         | exact congrArg _ (congrArg _ (Fin.ext (by omega))))
      | (have h' := congrArg Fin.val h
         have h1 := j.isLt
         simp only [Sum.elim_inl, Sum.elim_inr, hx0, hx1, hx2, hu0', hu1', hm0', hm1'] at h' h1
         omega)
      | (have h' := congrArg Fin.val h
         have h2 := j'.isLt
         simp only [Sum.elim_inl, Sum.elim_inr, hx0, hx1, hx2, hu0', hu1', hm0', hm1'] at h' h2
         omega)
      | (have h' := congrArg Fin.val h
         simp only [Sum.elim_inl, hx0, hx1, hx2] at h'
         omega)
  · intro y
    have hy := y.isLt
    by_cases y0 : y.val = 0
    · exact ⟨.inl 0, Fin.ext (by simp only [Sum.elim_inl, hx0', y0])⟩
    by_cases y1 : y.val = r + s + 4
    · exact ⟨.inl 1, Fin.ext (by simp only [Sum.elim_inl, hx1', y1])⟩
    by_cases y2 : y.val = s + 2
    · exact ⟨.inl 2, Fin.ext (by simp only [Sum.elim_inl, hx2', y2])⟩
    by_cases ys : y.val < s + 2
    · exact ⟨.inr ⟨0, ⟨y.val - 1, by rw [hm0]; omega⟩⟩, Fin.ext (by
        simp only [Sum.elim_inr, hu0]; omega)⟩
    · exact ⟨.inr ⟨1, ⟨y.val - (s + 3), by rw [hm1]; omega⟩⟩, Fin.ext (by
        simp only [Sum.elim_inr, hu1]; omega)⟩
  · rintro ⟨_ | _ | _ | a, ha⟩ ⟨_ | _ | _ | b, hb⟩ <;>
      first
      | omega
      | (rw [hadj]
         simp (config := { decide := true }) only [hx0, hx1, hx2, Fin.val_mk, ne_eq, Fin.mk.injEq,
           iff_true, iff_false, true_and, false_and, and_true, and_false,
           false_or, or_false, true_or, or_true, not_false_eq_true, not_true_eq_false]
         all_goals omega)
  · rintro ⟨_ | _ | _ | a, ha⟩ ⟨⟨_ | _ | i, hi⟩, j⟩ <;>
      first
      | omega
      | (rw [hadj]
         have hj := j.isLt
         have hjl : (j = Fin.last _ ↔ j.val = m ⟨_, hi⟩) :=
           ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
         have hj0 : (j = 0 ↔ j.val = 0) := ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
         rw [hjl, hj0]
         simp (config := { decide := true }) only [hx0, hx1, hx2, hu0', hu1', he0, he1, t01, t11,
           t21, t02, t12, t22, hm0', hm1', hx0', hx1', hx2', Fin.val_mk, Fin.mk.injEq, zero_add,
           Fin.ext_iff, v0, v1, v2,
           iff_true, iff_false, true_and, false_and, and_true, and_false,
           false_or, or_false, true_or, or_true, not_false_eq_true, not_true_eq_false] at hj ⊢
         all_goals omega)
  · rintro ⟨⟨_ | _ | i, hi⟩, j⟩ ⟨⟨_ | _ | i', hi'⟩, j'⟩ <;>
      first
      | omega
      | (rw [hadj]
         have h1 := j.isLt
         have h2 := j'.isLt
         simp (config := { decide := true }) only [hu0', hu1', hm0', hm1', Fin.mk.injEq,
           Sigma.mk.injEq, iff_true, iff_false, true_and, false_and, and_true, and_false,
           false_or, or_false, true_or, or_true, not_false_eq_true, not_true_eq_false] at h1 h2 ⊢
         all_goals omega)

/-- `G⁺_{n,r,s}` is `k`-ECC for every `k ≥ 4` (`r + s = n − 1`, `r, s ≥ 2`). -/
theorem ecc_gPlus {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {k : ℕ} (hk : 4 ≤ k) :
    (gPlus r s).ECCAt k :=
  (wecc_gPlus hr hs hk).eccAt

/-- **`K₅` minus an edge.** -/
def K5e : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}

theorem K5e_adj (a b : Fin 5) :
    K5e.Adj a b ↔ a ≠ b ∧ ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 0) := by
  simp only [K5e, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

instance : DecidableRel K5e.Adj := fun a b => decidable_of_iff _ (K5e_adj a b).symm

/-- **`K₅ − e` is weighted `k`-ECC** for every `k ≥ 4`: it is `G⁺_{5,2,2}`. -/
theorem wecc_K5e {k : ℕ} (hk : 4 ≤ k) : WECC K5e k := by
  have φ : gPlus 2 2 ≃g K5e :=
    { toEquiv := Equiv.swap (3 : Fin 5) 0
      map_rel_iff' := by
        intro a b
        rw [K5e_adj, gPlus_adj]
        revert a b
        decide }
  exact (wecc_gPlus le_rfl le_rfl hk).iso φ

/-- `K₅ − e` is `k`-ECC for every `k ≥ 4`. -/
theorem ecc_K5e {k : ℕ} (hk : 4 ≤ k) : K5e.ECCAt k := (wecc_K5e hk).eccAt

/-! ### Decorations -/

/-- **Decorated cones.** A graph obtained from an induced copy of `tcG m e` by pendant vertices,
ears on edges, hanging cliques and hanging weighted `k`-ECC blocks (`EarBlockExt`) is weighted
`k`-ECC for every `k ≥ 4`. -/
theorem wecc_of_tcG_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (e : ι → Equiv.Perm (Fin 3)) {k : ℕ} (hk : 4 ≤ k) (φ : TcV ι m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (tcG m e).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_core G (tcG m e) hk (wecc_tcG m e hk) φ hφ hadj (.inl 0) hext

end Outerplanar.Wecc
