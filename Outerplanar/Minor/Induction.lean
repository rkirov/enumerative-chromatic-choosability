/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Lobe
import Outerplanar.CliqueBuilt

/-!
# Induction over `K₂,₃`-minor-free graphs

* `induction_of_not_K23`: for a graph `G` with no `K₂,₃` minor, a property `P : Finset V → Prop`
  that holds for `∅` and is preserved by adding a vertex with at most one neighbour, an ear of at
  least one vertex on an edge, or a hanging triangle (a `K₄` with its apex) holds for `univ`;
* `earCliqueBuilt_of_not_K23`: every `K₂,₃`-minor-free graph is `EarCliqueBuilt G 1 univ`;
* `ecc_of_not_K23_of_four_le`: **every `K₂,₃`-minor-free graph is `k`-ECC for every `k ≥ 4`.**

The induction is strong induction on `U`: if some vertex of `U` has at most one neighbour in `U`
it is removed; otherwise Lemma LOBE (`Outerplanar/Minor/Lobe.lean`) is applied to `restrict G U`
with `Z = U`, `C = ∅`, and the piece it returns is removed. `restrict G U` has no Theta
certificate, since a Theta certificate of it is a `K₂,₃` minor of `G`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §1, "Induction principle"
(Fable subagent, refereed by Claude, 2026-11-29). The final step is
`ecc_of_earCliqueBuilt_of_four_le` (`Outerplanar/CliqueBuilt.lean`).

Formalized by Claude.
-/

namespace Outerplanar

open Finset

section Vec3

variable {W : Type} {x y t : W}

theorem vec3_cases (j : Fin 3) : ![x, y, t] j = x ∨ ![x, y, t] j = y ∨ ![x, y, t] j = t := by
  fin_cases j <;> simp

theorem vec3_injective (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    Function.Injective ![x, y, t] := by
  intro j j' e
  fin_cases j <;> fin_cases j' <;> simp_all [eq_comm]

theorem vec3_adj {G : SimpleGraph W} (gxy : G.Adj x y) (gxt : G.Adj x t) (gyt : G.Adj y t)
    (j j' : Fin 3) (hne : j ≠ j') : G.Adj (![x, y, t] j) (![x, y, t] j') := by
  fin_cases j <;> fin_cases j' <;> simp_all [G.adj_comm]

end Vec3

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Induction over a `K₂,₃`-minor-free graph** by pendant vertices, ears of at least one
vertex on edges, and hanging triangles. -/
theorem induction_of_not_K23 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) (P : Finset V → Prop)
    (hempty : P ∅)
    (hpendant : ∀ (S : Finset V) (x : V), x ∉ S → P S → (S.filter (G.Adj x)).card ≤ 1 →
      P (insert x S))
    (hear : ∀ (S : Finset V) (m : ℕ), 1 ≤ m → ∀ u v, u ∈ S → v ∈ S → G.Adj u v →
      ∀ x : Fin m → V, Function.Injective x → (∀ j, x j ∉ S) → P S →
      (∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v)) →
      (∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) →
      P (S ∪ univ.image x))
    (hclique : ∀ (S : Finset V) (w : V), w ∈ S → ∀ x : Fin 3 → V, Function.Injective x →
      (∀ j, x j ∉ S) → P S → (∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ y = w) →
      (∀ j j', G.Adj (x j) (x j') ↔ j ≠ j') → P (S ∪ univ.image x)) :
    P univ := by
  suffices key : ∀ n, ∀ U : Finset V, U.card = n → P U from key _ univ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact hempty
  -- a vertex with at most one neighbour in `U`
  by_cases hp : ∃ x ∈ U, ((U.erase x).filter (G.Adj x)).card ≤ 1
  · obtain ⟨x, hx, hdeg⟩ := hp
    have hPx := ih _ (hn ▸ card_erase_lt_of_mem hx) (U.erase x) rfl
    have := hpendant (U.erase x) x (notMem_erase x U) hPx hdeg
    rwa [insert_erase hx] at this
  push Not at hp
  -- otherwise apply Lemma LOBE to `restrict G U`
  set H := restrict G (U : Set V) with hH
  have hT : ¬ Theta H := fun h => hG (theta_isMinor h).of_restrict
  have hadjU : ∀ a b, H.Adj a b ↔ G.Adj a b ∧ a ∈ U ∧ b ∈ U := fun a b => Iff.rfl
  have hlobe := lobe hT (Z := (U : Set V)) (C := ∅) ⟨x₀, hx₀⟩ ⟨x₀, Set.empty_subset _⟩
    (Set.disjoint_empty _) (fun z _ y hzy => Or.inl ((hadjU z y).mp hzy).2.2) (by
      intro z hz
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (hp z hz)
      rw [mem_filter, mem_erase] at ha hb
      exact ⟨a, b, hab, (hadjU z a).mpr ⟨ha.2, hz, ha.1.2⟩, (hadjU z b).mpr ⟨hb.2, hz, hb.1.2⟩⟩)
  rcases hlobe with ⟨m, x, u, v, hm, hinj, hxU, huv, hxu, hxv, hold, hnew⟩ |
    ⟨x, y, t, w, hxU, hyU, htU, hxy, hxt, hyt, axy, axt, ayt, axw, ayw, atw, hNx, hNy, hNt⟩
  · -- an ear
    have hxU' : ∀ j, x j ∈ U := hxU
    have himg : univ.image x ⊆ U := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      exact hxU' j
    set S := U \ univ.image x with hS
    have hSU : S ⊂ U := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h (hxU' ⟨0, hm⟩)
      rw [mem_sdiff] at this
      exact this.2 (mem_image_of_mem _ (mem_univ _))
    have hPS := ih _ (hn ▸ card_lt_card hSU) S rfl
    have hmemS : ∀ y, y ∈ S ↔ y ∈ U ∧ ∀ j, x j ≠ y := by
      intro y
      rw [hS, mem_sdiff, mem_image]
      simp
    obtain ⟨guv, huU, hvU⟩ := (hadjU u v).mp huv
    have := hear S m hm u v ((hmemS u).mpr ⟨huU, hxu⟩) ((hmemS v).mpr ⟨hvU, hxv⟩) guv x hinj
      (fun j hj => ((hmemS _).mp hj).2 j rfl) hPS ?_ ?_
    · rwa [hS, sdiff_union_of_subset himg] at this
    · intro j y hy
      obtain ⟨hyU', hy'⟩ := (hmemS y).mp hy
      rw [← hold j y hy', hadjU]
      exact ⟨fun h => ⟨h, hxU' j, hyU'⟩, fun h => h.1⟩
    · intro j j'
      rw [← hnew j j', hadjU]
      exact ⟨fun h => ⟨h, hxU' j, hxU' j'⟩, fun h => h.1⟩
  · -- a hanging triangle `x, y, t` with apex `w`
    have hxU' : x ∈ U := hxU
    have hyU' : y ∈ U := hyU
    have htU' : t ∈ U := htU
    obtain ⟨gxy, -, -⟩ := (hadjU x y).mp axy
    obtain ⟨gxt, -, -⟩ := (hadjU x t).mp axt
    obtain ⟨gyt, -, -⟩ := (hadjU y t).mp ayt
    obtain ⟨gxw, -, hwU⟩ := (hadjU x w).mp axw
    obtain ⟨gyw, -, -⟩ := (hadjU y w).mp ayw
    obtain ⟨gtw, -, -⟩ := (hadjU t w).mp atw
    set f : Fin 3 → V := ![x, y, t] with hfdef
    have hf : ∀ j, f j = x ∨ f j = y ∨ f j = t := fun j => vec3_cases j
    have hf0 : f 0 = x := rfl
    have hf1 : f 1 = y := rfl
    have hf2 : f 2 = t := rfl
    have hfU : ∀ j, f j ∈ U := by
      intro j; rcases hf j with e | e | e <;> rw [e] <;> assumption
    have hinj : Function.Injective f := vec3_injective hxy hxt hyt
    have himg : univ.image f ⊆ U := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := mem_image.mp hz
      exact hfU j
    set S := U \ univ.image f with hS
    have hmemS : ∀ z, z ∈ S ↔ z ∈ U ∧ z ≠ x ∧ z ≠ y ∧ z ≠ t := by
      intro z
      rw [hS, mem_sdiff, mem_image]
      constructor
      · rintro ⟨hz, hz'⟩
        exact ⟨hz, fun e => hz' ⟨0, mem_univ _, hf0.trans e.symm⟩,
          fun e => hz' ⟨1, mem_univ _, hf1.trans e.symm⟩,
          fun e => hz' ⟨2, mem_univ _, hf2.trans e.symm⟩⟩
      · rintro ⟨hz, hzx, hzy, hzt⟩
        refine ⟨hz, ?_⟩
        rintro ⟨j, -, e⟩
        rcases hf j with e' | e' | e' <;> rw [e'] at e
        exacts [hzx e.symm, hzy e.symm, hzt e.symm]
    have hSU : S ⊂ U := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact ((hmemS x).mp (h hxU')).2.1 rfl
    have hPS := ih _ (hn ▸ card_lt_card hSU) S rfl
    have hwS : w ∈ S := (hmemS w).mpr ⟨hwU, (G.ne_of_adj gxw).symm, (G.ne_of_adj gyw).symm,
      (G.ne_of_adj gtw).symm⟩
    have hN : ∀ a, (a = x ∨ a = y ∨ a = t) → ∀ b, H.Adj a b →
        b = x ∨ b = y ∨ b = t ∨ b = w := by
      rintro a (rfl | rfl | rfl) b hb
      · rcases hNx b hb with e | e | e <;> simp [e]
      · rcases hNy b hb with e | e | e <;> simp [e]
      · rcases hNt b hb with e | e | e <;> simp [e]
    have hfS : ∀ j, f j ∉ S := by
      intro j hj
      have h' := (hmemS _).mp hj
      rcases hf j with e | e | e
      exacts [h'.2.1 e, h'.2.2.1 e, h'.2.2.2 e]
    have := hclique S w hwS f hinj hfS hPS ?_ ?_
    · rwa [hS, sdiff_union_of_subset himg] at this
    · intro j z hz
      obtain ⟨hzU, hzx, hzy, hzt⟩ := (hmemS z).mp hz
      constructor
      · intro hjz
        rcases hN (f j) (hf j) z ((hadjU _ _).mpr ⟨hjz, hfU j, hzU⟩) with e | e | e | e
        exacts [absurd e hzx, absurd e hzy, absurd e hzt, e]
      · rintro rfl
        rcases hf j with e | e | e <;> rw [e] <;> assumption
    · intro j j'
      constructor
      · intro h e
        subst e
        exact G.loopless.irrefl _ h
      · exact vec3_adj gxy gxt gyt j j'

/-- **Every `K₂,₃`-minor-free graph is built by pendant vertices, ears on edges and hanging
cliques.** -/
theorem earCliqueBuilt_of_not_K23 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) : EarCliqueBuilt G 1 univ :=
  induction_of_not_K23 G h (EarCliqueBuilt G 1) .empty
    (fun S x hx hS hdeg => .pendant S x hx hS hdeg)
    (fun S m hm u v hu hv huv x hinj hxS hS hold hnew =>
      .ear S m hm hm u v hu hv huv x hinj hxS hS hold hnew)
    (fun S w hw x hinj hxS hS hold hnew => .clique S w hw 3 x hinj hxS hS hold hnew)

/-- **Every `K₂,₃`-minor-free graph is `k`-ECC for every `k ≥ 4`.** -/
theorem ecc_of_not_K23_of_four_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 4 ≤ k) (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) : G.ECCAt k :=
  ecc_of_earCliqueBuilt_of_four_le G hk (earCliqueBuilt_of_not_K23 G h)

end Outerplanar
