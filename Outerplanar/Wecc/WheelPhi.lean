/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelStrip

/-!
# Chain-type hub-consistent labellings (Lemma Φ)

For all lists `L_h, L_1, …, L_q` there is a hub-consistent labelling whose strip bijections
`τ_j = ℓ_{j+1}⁻¹ ℓ_j` are all of chain type (`lemmaPhi : LemmaPhiHyp k q`).

The proof here is not the potential argument of the paper. Every rim labelling is the hub
labelling on the hub colours and **order-preserving** on the other colours (`exists_monoLab`).
A cycle of `τ_j` inside `L_j ∩ L_{j+1}` avoids the hub colours (they are fixed points), and on
non-hub colours `τ_j` is strictly increasing, so the cycle is a fixed point
(`chainType_of_mono`).

## Provenance

`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.4 (Lemma Φ, refereed CORRECT in
`ai_research_notes/k24free/REFEREE_WHEELS.md`, §1.1), used in
`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★, refereed in
`ai_research_notes/k24free/REFEREE_CHAINS.md`) (2026-12 AI research collaboration on this
repository). The order-preserving construction replaces the paper's potential argument.

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- The labels left for the non-hub colours of `L`. -/
def freeLab (k : ℕ) (Lh : Finset ℕ) (ℓh : ℕ → ℕ) (L : Finset ℕ) : Finset ℕ :=
  range k \ (L ∩ Lh).image ℓh

theorem card_freeLab {k : ℕ} {Lh L : Finset ℕ} {ℓh : ℕ → ℕ}
    (hinj : Set.InjOn ℓh (Lh : Set ℕ)) (hmaps : Set.MapsTo ℓh (Lh : Set ℕ) (range k : Set ℕ))
    (hL : L.card = k) : (L \ Lh).card = (freeLab k Lh ℓh L).card := by
  have hsub : (L ∩ Lh).image ℓh ⊆ range k := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    exact mem_coe.mp (hmaps (mem_coe.mpr (mem_inter.mp hc).2))
  have hci : ((L ∩ Lh).image ℓh).card = (L ∩ Lh).card :=
    card_image_of_injOn (hinj.mono (fun c hc => (mem_inter.mp (mem_coe.mp hc)).2))
  have h1 := card_sdiff_add_card_inter L Lh
  rw [freeLab, card_sdiff_of_subset hsub, card_range, hci]
  omega

/-- **Order-preserving extension**: a labelling of `L` that is `ℓh` on the hub colours and
strictly increasing on the others. -/
theorem exists_monoLab {k : ℕ} {Lh L : Finset ℕ} {ℓh : ℕ → ℕ}
    (hinj : Set.InjOn ℓh (Lh : Set ℕ)) (hmaps : Set.MapsTo ℓh (Lh : Set ℕ) (range k : Set ℕ))
    (hL : L.card = k) :
    ∃ ℓ : ℕ → ℕ, Set.BijOn ℓ (L : Set ℕ) (range k : Set ℕ) ∧
      (∀ c ∈ L, c ∈ Lh → ℓ c = ℓh c) ∧ StrictMonoOn ℓ ((L \ Lh : Finset ℕ) : Set ℕ) := by
  set N := L \ Lh with hN
  set Y := freeLab k Lh ℓh L with hY
  have hcard : N.card = Y.card := card_freeLab hinj hmaps hL
  set e : N ≃o Y := (N.orderIsoOfFin rfl).symm.trans (Y.orderIsoOfFin hcard.symm) with he
  set ℓ : ℕ → ℕ := fun c => if hc : c ∈ N then ((e ⟨c, hc⟩ : Y) : ℕ) else ℓh c with hℓ
  have hℓN : ∀ c (hc : c ∈ N), ℓ c = ((e ⟨c, hc⟩ : Y) : ℕ) := fun c hc => by
    simp only [hℓ]; exact dite_eq_left hc
  have hℓH : ∀ c, c ∉ N → ℓ c = ℓh c := fun c hc => by
    simp only [hℓ]; exact dite_eq_right hc
  have hYsub : ∀ a ∈ Y, a ∈ range k ∧ ∀ c ∈ L, c ∈ Lh → ℓh c ≠ a := by
    intro a ha
    rw [hY, freeLab, mem_sdiff] at ha
    exact ⟨ha.1, fun c hc hch h => ha.2 (mem_image.mpr ⟨c, mem_inter.mpr ⟨hc, hch⟩, h⟩)⟩
  have hnotN : ∀ c ∈ L, c ∉ N → c ∈ Lh := fun c hc hcN => by
    by_contra h; exact hcN (mem_sdiff.mpr ⟨hc, h⟩)
  refine ⟨ℓ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- maps to
    intro c hc
    rw [mem_coe] at hc ⊢
    by_cases hcN : c ∈ N
    · rw [hℓN c hcN]; exact (hYsub _ (e ⟨c, hcN⟩).2).1
    · rw [hℓH c hcN]; exact mem_coe.mp (hmaps (mem_coe.mpr (hnotN c hc hcN)))
  · -- injective
    intro c hc d hd hcd
    rw [mem_coe] at hc hd
    by_cases hcN : c ∈ N <;> by_cases hdN : d ∈ N
    · rw [hℓN c hcN, hℓN d hdN] at hcd
      have := e.injective (Subtype.ext hcd)
      exact congrArg Subtype.val this
    · rw [hℓN c hcN, hℓH d hdN] at hcd
      exact absurd hcd.symm ((hYsub _ (e ⟨c, hcN⟩).2).2 d hd (hnotN d hd hdN))
    · rw [hℓH c hcN, hℓN d hdN] at hcd
      exact absurd hcd ((hYsub _ (e ⟨d, hdN⟩).2).2 c hc (hnotN c hc hcN))
    · rw [hℓH c hcN, hℓH d hdN] at hcd
      exact hinj (mem_coe.mpr (hnotN c hc hcN)) (mem_coe.mpr (hnotN d hd hdN)) hcd
  · -- surjective
    intro a ha
    rw [mem_coe] at ha
    by_cases haY : a ∈ Y
    · set x := e.symm ⟨a, haY⟩ with hx
      refine ⟨x.1, mem_coe.mpr (mem_sdiff.mp x.2).1, ?_⟩
      rw [hℓN x.1 x.2]
      simp [hx]
    · rw [hY, freeLab, mem_sdiff] at haY
      push Not at haY
      obtain ⟨c, hc, rfl⟩ := mem_image.mp (haY ha)
      obtain ⟨hcL, hcH⟩ := mem_inter.mp hc
      refine ⟨c, mem_coe.mpr hcL, ?_⟩
      exact hℓH c (fun h => (mem_sdiff.mp h).2 hcH)
  · intro c hc hch
    exact hℓH c (fun h => (mem_sdiff.mp h).2 hch)
  · intro c hc d hd hcd
    rw [mem_coe] at hc hd
    rw [hℓN c hc, hℓN d hd]
    have : (⟨c, hc⟩ : N) < ⟨d, hd⟩ := hcd
    exact e.strictMono this

/-- Iterating a map that preserves a transitive irreflexive relation along an orbit. -/
theorem iter_rel {σ : ℕ → ℕ} {c n : ℕ} (r : ℕ → ℕ → Prop) (hr : ∀ a b d, r a b → r b d → r a d)
    (P : ℕ → Prop) (hP : ∀ j ≤ n + 1, P (σ^[j] c))
    (hmono : ∀ x y, P x → P y → P (σ x) → P (σ y) → r x y → r (σ x) (σ y))
    (h0 : r c (σ c)) : ∀ j ≤ n, r c (σ^[j + 1] c) ∧ r (σ^[j] c) (σ^[j + 1] c) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨h0, h0⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : r (σ^[j + 1] c) (σ^[j + 2] c) := by
      have := hmono _ _ (hP j (by omega)) (hP (j + 1) (by omega))
        (by rw [← Function.iterate_succ_apply' σ]; exact hP (j + 1) (by omega))
        (by rw [← Function.iterate_succ_apply' σ]; exact hP (j + 2) (by omega)) h2
      rwa [← Function.iterate_succ_apply' σ, ← Function.iterate_succ_apply' σ] at this
    exact ⟨hr _ _ _ h1 h3, h3⟩

/-- **Chain type from monotone labellings.** If both labellings are hub-consistent and strictly
increasing off the hub list, then `ℓ_T⁻¹ ℓ_S` is of chain type. -/
theorem chainType_of_mono {k : ℕ} {Lh S T : Finset ℕ} {ℓh ℓS ℓT : ℕ → ℕ}
    (hS : Set.BijOn ℓS (S : Set ℕ) (range k : Set ℕ))
    (hT : Set.BijOn ℓT (T : Set ℕ) (range k : Set ℕ))
    (hhS : ∀ c ∈ S, c ∈ Lh → ℓS c = ℓh c) (hhT : ∀ c ∈ T, c ∈ Lh → ℓT c = ℓh c)
    (hmS : StrictMonoOn ℓS ((S \ Lh : Finset ℕ) : Set ℕ))
    (hmT : StrictMonoOn ℓT ((T \ Lh : Finset ℕ) : Set ℕ)) :
    ChainType S T (fun c => labInv ℓT T (ℓS c)) := by
  set σ : ℕ → ℕ := fun c => labInv ℓT T (ℓS c) with hσ
  have f1 : ∀ c ∈ S, σ c ∈ T ∧ ℓT (σ c) = ℓS c := fun c hc =>
    labInv_spec hT (mem_coe.mp (hS.mapsTo (mem_coe.mpr hc)))
  have f2 : ∀ c ∈ S, c ∈ T → c ∈ Lh → σ c = c := fun c hcS hcT hch => by
    obtain ⟨h1, h2⟩ := f1 c hcS
    rw [hhS c hcS hch, ← hhT c hcT hch] at h2
    exact hT.injOn (mem_coe.mpr h1) (mem_coe.mpr hcT) h2
  have f3 : ∀ x y, x ∈ S ∧ x ∉ Lh → y ∈ S ∧ y ∉ Lh → σ x ∉ Lh → σ y ∉ Lh → x < y →
      σ x < σ y := by
    intro x y hx hy hσx hσy hxy
    have hlt := hmS (mem_coe.mpr (mem_sdiff.mpr hx)) (mem_coe.mpr (mem_sdiff.mpr hy)) hxy
    rw [← (f1 x hx.1).2, ← (f1 y hy.1).2] at hlt
    exact (hmT.lt_iff_lt (mem_coe.mpr (mem_sdiff.mpr ⟨(f1 x hx.1).1, hσx⟩))
      (mem_coe.mpr (mem_sdiff.mpr ⟨(f1 y hy.1).1, hσy⟩))).mp hlt
  intro c hc n hj hcyc
  by_contra hne
  -- the orbit avoids the hub colours
  have hc0 : c ∉ Lh := fun h => hne (f2 c hc (hj 0 (Nat.zero_le n)).2 h)
  have hstay : ∀ j, σ (σ^[j] c) = σ^[j] c → ∀ m, σ^[j + m] c = σ^[j] c := by
    intro j hfix m
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hfix]
  have horb : ∀ j ≤ n + 1, σ^[j] c ∉ Lh := by
    intro j hjn hjh
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · obtain ⟨hS', hT'⟩ := hj j (by omega)
      have := hstay j (f2 _ hS' hT' hjh) (n + 1 - j)
      rw [Nat.add_sub_cancel' hlt.le, hcyc] at this
      exact hc0 (this ▸ hjh)
    · rw [show j = n + 1 by omega, hcyc] at hjh
      exact hc0 hjh
  have hP : ∀ j ≤ n + 1, σ^[j] c ∈ S ∧ σ^[j] c ∉ Lh := by
    intro j hjn
    refine ⟨?_, horb j hjn⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact (hj j (by omega)).1
    · rw [show j = n + 1 by omega, hcyc]; exact hc
  rcases lt_trichotomy c (σ c) with hlt | heq | hgt
  · have := (iter_rel (σ := σ) (n := n) (· < ·) (fun _ _ _ => lt_trans)
      (fun x => x ∈ S ∧ x ∉ Lh) hP (fun x y hx hy hx' hy' => f3 x y hx hy hx'.2 hy'.2) hlt
      n le_rfl).1
    rw [hcyc] at this
    exact lt_irrefl _ this
  · exact hne heq.symm
  · have := (iter_rel (σ := σ) (n := n) (fun a b => b < a) (fun _ _ _ h1 h2 => lt_trans h2 h1)
      (fun x => x ∈ S ∧ x ∉ Lh) hP (fun x y hx hy hx' hy' h => f3 y x hy hx hy'.2 hx'.2 h)
      hgt n le_rfl).1
    rw [hcyc] at this
    exact lt_irrefl _ this

/-- **Lemma Φ**: chain-type hub-consistent labellings exist for all lists. -/
theorem lemmaPhi (k q : ℕ) : LemmaPhiHyp k q := by
  intro Lh Lr hLh hLr
  obtain ⟨ℓh, hℓh, -, -⟩ := exists_monoLab (k := k) (Lh := ∅) (L := Lh) (ℓh := fun _ => 0)
    (by simp) (fun _ h => absurd h (by simp)) hLh
  have hex := fun j => exists_monoLab hℓh.injOn hℓh.mapsTo (hLr j)
  choose ℓr hℓr hhub hmono using hex
  exact ⟨ℓh, ℓr, hℓh, hℓr, hhub, fun j =>
    chainType_of_mono (hℓr j) (hℓr _) (hhub j) (hhub _) (hmono j) (hmono _)⟩

end Outerplanar.Wecc
