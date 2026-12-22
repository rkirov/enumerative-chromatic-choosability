/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Conn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Neighbourhoods, packings and `K₂,ₜ` minors

* `nbd G Y`: the vertices outside `Y` with a neighbour in `Y`;
* `Packing 𝒦`: the members of `𝒦` are pairwise disjoint;
* `isMinor_K2t`: two disjoint connected poles and `t` disjoint connected sets touching both of them
  give a `K₂,ₜ` minor. Its two uses are `card_packing_lt` (the poles are single vertices) and
  `card_common_nbd_lt` (the `t` sets are single vertices).

## Provenance

Paper proof: `ai_research_notes/MINOR_DICHOTOMY_STAGE3_PROOF.md`, "Notation" (Claude, 2026-12-22).
Formalized by Claude.
-/

namespace Outerplanar.Wecc.Dichotomy

open Finset Relation

variable {V : Type} {G : SimpleGraph V}

/-- The members of `𝒦` are pairwise disjoint. -/
def Packing (𝒦 : Finset (Finset V)) : Prop :=
  ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, ∀ x ∈ K, x ∈ L → K = L

/-- **A `K₂,ₜ` minor** from two disjoint connected poles `P`, `Q` and a packing of at least `t`
connected sets, off the poles, each joined to both. -/
theorem isMinor_K2t {t : ℕ} {P Q : Set V} (hP : P.Nonempty) (hQ : Q.Nonempty) (cP : IsConn G P)
    (cQ : IsConn G Q) (hPQ : ∀ x ∈ P, x ∉ Q) {𝒦 : Finset (Finset V)} (hd : Packing 𝒦)
    (hc : ∀ K ∈ 𝒦, IsConn G (K : Set V)) (hoff : ∀ K ∈ 𝒦, ∀ x ∈ K, x ∉ P ∧ x ∉ Q)
    (aP : ∀ K ∈ 𝒦, ∃ x ∈ P, ∃ y ∈ K, G.Adj x y) (aQ : ∀ K ∈ 𝒦, ∃ x ∈ Q, ∃ y ∈ K, G.Adj x y)
    (ht : t ≤ 𝒦.card) : IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := by
  let f : Fin t → 𝒦 := fun i => 𝒦.equivFin.symm (Fin.castLE ht i)
  have hf : Function.Injective f :=
    𝒦.equivFin.symm.injective.comp (Fin.castLE_injective ht)
  let L : Fin 2 → Set V := fun i => if i = 0 then P else Q
  let R : Fin t → Set V := fun i => ((f i : Finset V) : Set V)
  have hadj : ∀ i j, ∃ x ∈ L i, ∃ y ∈ R j, G.Adj x y := by
    intro i j
    by_cases hi : i = 0
    · simp only [L, ite_eq_left hi]
      exact aP _ (f j).2
    · simp only [L, ite_eq_right hi]
      exact aQ _ (f j).2
  have hLR : ∀ i j, ∀ x ∈ R j, x ∉ L i := by
    intro i j x hx
    by_cases hi : i = 0
    · simpa only [L, ite_eq_left hi] using (hoff _ (f j).2 x hx).1
    · simpa only [L, ite_eq_right hi] using (hoff _ (f j).2 x hx).2
  refine ⟨Sum.elim L R, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · by_cases hi : i = 0
      · simpa only [Sum.elim_inl, L, ite_eq_left hi] using hP
      · simpa only [Sum.elim_inl, L, ite_eq_right hi] using hQ
    · obtain ⟨x, _, y, hy, _⟩ := aP _ (f i).2
      exact ⟨y, hy⟩
  · rintro (i | i) (j | j) hne x hx hx'
    · have hij : i ≠ j := fun e => hne (e ▸ rfl)
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun e => hij (hi.trans e.symm)
        simp only [Sum.elim_inl, L, ite_eq_left hi, ite_eq_right hj] at hx hx'
        exact hPQ x hx hx'
      · have hj : j = 0 := by omega
        simp only [Sum.elim_inl, L, ite_eq_right hi, ite_eq_left hj] at hx hx'
        exact hPQ x hx' hx
    · exact hLR i j x hx' hx
    · exact hLR j i x hx hx'
    · exact hne (congrArg Sum.inr (hf (Subtype.ext (hd _ (f i).2 _ (f j).2 x hx hx'))))
  · rintro (i | i) x hx y hy
    · by_cases hi : i = 0
      · simp only [Sum.elim_inl, L, ite_eq_left hi] at hx hy ⊢
        exact cP.walk hx hy
      · simp only [Sum.elim_inl, L, ite_eq_right hi] at hx hy ⊢
        exact cQ.walk hx hy
    · exact (hc _ (f i).2).walk hx hy
  · rintro (i | i) (j | j) h
    · simp at h
    · exact hadj i j
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj j i
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp at h

/-! ### Neighbourhoods -/

section Nbd

variable [Fintype V]

open Classical in
/-- The vertices outside `Y` with a neighbour in `Y`. -/
noncomputable def nbd (G : SimpleGraph V) (Y : Finset V) : Finset V :=
  univ.filter fun z => z ∉ Y ∧ ∃ y ∈ Y, G.Adj y z

theorem mem_nbd {Y : Finset V} {z : V} : z ∈ nbd G Y ↔ z ∉ Y ∧ ∃ y ∈ Y, G.Adj y z := by
  simp only [nbd, mem_filter, mem_univ, true_and]

theorem notMem_of_mem_nbd {Y : Finset V} {z : V} (h : z ∈ nbd G Y) : z ∉ Y := (mem_nbd.mp h).1

/-- With single vertices `u ≠ v` as poles: a packing of connected sets touching both has fewer than
`t` members. -/
theorem card_packing_lt {t : ℕ} (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    {u v : V} (huv : u ≠ v) {𝒦 : Finset (Finset V)} (hd : Packing 𝒦)
    (h : ∀ K ∈ 𝒦, IsConn G (K : Set V) ∧ u ∈ nbd G K ∧ v ∈ nbd G K) : 𝒦.card < t := by
  by_contra ht
  refine hG (isMinor_K2t (P := {u}) (Q := {v}) (Set.singleton_nonempty u)
    (Set.singleton_nonempty v) (isConn_singleton G u) (isConn_singleton G v) ?_ hd
    (fun K hK => (h K hK).1) ?_ ?_ ?_ (not_lt.mp ht))
  · rintro x rfl
    exact huv
  · intro K hK x hx
    obtain ⟨_, h1, h2⟩ := h K hK
    exact ⟨fun e => (mem_nbd.mp h1).1 (e ▸ hx), fun e => (mem_nbd.mp h2).1 (e ▸ hx)⟩
  · intro K hK
    obtain ⟨y, hy, hyz⟩ := (mem_nbd.mp (h K hK).2.1).2
    exact ⟨u, rfl, y, hy, hyz.symm⟩
  · intro K hK
    obtain ⟨y, hy, hyz⟩ := (mem_nbd.mp (h K hK).2.2).2
    exact ⟨v, rfl, y, hy, hyz.symm⟩

/-- With two disjoint connected poles: fewer than `t` vertices off the poles touch both. -/
theorem card_common_nbd_lt {t : ℕ} (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G)
    {D : Set V} {Y Z : Finset V} (hD : D.Nonempty) (hY : Y.Nonempty) (cD : IsConn G D)
    (cY : IsConn G (Y : Set V)) (hDY : ∀ x ∈ D, x ∉ Y)
    (hZ : ∀ z ∈ Z, z ∉ D ∧ z ∈ nbd G Y ∧ ∃ d ∈ D, G.Adj d z) : Z.card < t := by
  classical
  by_contra ht
  have key : ∀ K ∈ Z.image (fun z => ({z} : Finset V)), ∃ z ∈ Z, K = {z} := by
    intro K hK
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hK
    exact ⟨z, hz, rfl⟩
  refine hG (isMinor_K2t (P := D) (Q := (Y : Set V)) (𝒦 := Z.image fun z => {z}) hD
    (by exact_mod_cast hY) cD cY (by exact_mod_cast hDY) ?_ ?_ ?_ ?_ ?_ ?_)
  · intro K hK L hL x hx hx'
    obtain ⟨z, _, rfl⟩ := key K hK
    obtain ⟨w, _, rfl⟩ := key L hL
    rw [mem_singleton] at hx hx'
    rw [← hx, ← hx']
  · intro K hK
    obtain ⟨z, _, rfl⟩ := key K hK
    rw [coe_singleton]
    exact isConn_singleton G z
  · intro K hK x hx
    obtain ⟨z, hz, rfl⟩ := key K hK
    rw [mem_singleton] at hx
    subst hx
    exact ⟨(hZ x hz).1, fun h => notMem_of_mem_nbd (hZ x hz).2.1 (mem_coe.mp h)⟩
  · intro K hK
    obtain ⟨z, hz, rfl⟩ := key K hK
    obtain ⟨d, hd, hdz⟩ := (hZ z hz).2.2
    exact ⟨d, hd, z, mem_singleton_self z, hdz⟩
  · intro K hK
    obtain ⟨z, hz, rfl⟩ := key K hK
    obtain ⟨y, hy, hyz⟩ := (mem_nbd.mp (hZ z hz).2.1).2
    exact ⟨y, mem_coe.mpr hy, z, mem_singleton_self z, hyz⟩
  · rw [card_image_of_injective _ singleton_injective]
    exact not_lt.mp ht

/-! ### Components of a finite set -/

open Classical in
/-- The component of `a` in `G[U]`, as a finset. -/
noncomputable def cpt (G : SimpleGraph V) (U : Finset V) (a : V) : Finset V :=
  univ.filter fun z => z ∈ comp G (U : Set V) a

theorem coe_cpt (U : Finset V) (a : V) : (cpt G U a : Set V) = comp G (U : Set V) a := by
  ext z
  simp only [cpt, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]

theorem mem_cpt {U : Finset V} {a z : V} : z ∈ cpt G U a ↔ z ∈ comp G (U : Set V) a := by
  rw [← coe_cpt, mem_coe]

theorem mem_cpt_self (U : Finset V) (a : V) : a ∈ cpt G U a := mem_cpt.mpr (mem_comp_self _ _)

theorem isConn_cpt (U : Finset V) (a : V) : IsConn G (cpt G U a : Set V) := by
  rw [coe_cpt]; exact isConn_comp _ _

theorem cpt_subset {U : Finset V} {a : V} (ha : a ∈ U) : cpt G U a ⊆ U := fun _ hz =>
  mem_coe.mp (comp_subset (mem_coe.mpr ha) (mem_cpt.mp hz))

/-- The neighbours of a component of `G[U]` lie outside `U`. -/
theorem notMem_of_mem_nbd_cpt {U : Finset V} {a z : V} (h : z ∈ nbd G (cpt G U a)) : z ∉ U := by
  obtain ⟨h1, y, hy, hyz⟩ := mem_nbd.mp h
  exact fun hz => h1 (mem_cpt.mpr (comp_closed (mem_cpt.mp hy) (mem_coe.mpr hz) hyz))

/-- Two components of `G[U]` that meet are equal. -/
theorem cpt_eq_of_mem {U : Finset V} {a b z : V} (ha : a ∈ U) (hb : b ∈ U) (hza : z ∈ cpt G U a)
    (hzb : z ∈ cpt G U b) : cpt G U a = cpt G U b := by
  have key : ∀ a b, a ∈ U → b ∈ U → z ∈ cpt G U a → z ∈ cpt G U b → cpt G U b ⊆ cpt G U a := by
    intro a b _ hb hza hzb w hw
    exact mem_cpt.mpr (ReflTransGen.trans
      (mem_comp_of_inter (mem_coe.mpr hb) (mem_cpt.mp hza) (mem_cpt.mp hzb)) (mem_cpt.mp hw))
  exact subset_antisymm (key b a hb ha hzb hza) (key a b ha hb hza hzb)

/-- A connected set avoiding `nbd G Y` and meeting `Y` lies in `Y`. -/
theorem subset_of_conn {Y K : Finset V} (hK : IsConn G (K : Set V)) (hN : ∀ z ∈ K, z ∉ nbd G Y)
    {a : V} (haK : a ∈ K) (haY : a ∈ Y) : K ⊆ Y := by
  intro z hz
  have h := hK a haK z hz
  induction h with
  | refl => exact haY
  | @tail b c hab hbc ih =>
    by_contra hc
    have hb : b ∈ K := mem_coe.mp (mem_of_reflTransGen hab (mem_coe.mpr haK))
    exact hN c (mem_coe.mp hbc.2) (mem_nbd.mpr ⟨hc, b, ih hb, hbc.1⟩)

end Nbd

end Outerplanar.Wecc.Dichotomy
