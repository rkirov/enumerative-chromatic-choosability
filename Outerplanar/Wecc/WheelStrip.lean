/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.TransportGraph
import Outerplanar.Wecc.ChainCH

/-!
# Wheels with all rim edges replaced by strips: the assembly of Theorem W★

`wheelStrips q m` is the wheel with hub `inl none` and rim `inl (some j)`, `j : Fin q`, in which
the rim edge from `j` to `j + 1` (`finRotate q j`) is replaced by a path with `m j + 1` interior
vertices, and the spokes are kept. (General strips: their face paths are these paths, and the
rest of a strip is a decoration, `wecc_of_core`.)

* `starG q` — the kept edges: the spokes;
* `HubChainLab` — a *hub-consistent labelling* whose rim bijections `ℓ_{j+1}⁻¹ ℓ_j` are of chain
  type; `LemmaPhiHyp k q` says one exists for all lists (Lemma Φ);
* `WheelRatioHyp k q m` — the ratios of the rim strips lie in `[ρ(1 - ε₀), ρ(1 + ε₀)]`,
  `ε₀ = 1 / (k (k - 2) (k - 3))` (Lemma R);
* `wecc_wheelStrips_of` — **Theorem W★ (no spoke) from its ingredients**: Theorem B^ch
  (`transport_subdivG`), Theorem CH (`ch`), (R1) on `𝔻_k × [t₂, ρ]`, CH₁ up to `ρ² (1 + ε₀)`,
  Lemma Φ and Lemma R.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★), with Lemma Φ and Lemma R of
`ai_research_notes/k24free/FABLE_WHEELS.md`, §5.1 and §5.4; refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md`, §5 (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The spokes: the hub `none` is adjacent to every rim vertex `some j`. -/
def starG (q : ℕ) : SimpleGraph (Option (Fin q)) where
  Adj a b := a.isNone ≠ b.isNone
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (q : ℕ) : DecidableRel (starG q).Adj := fun a b =>
  inferInstanceAs (Decidable (a.isNone ≠ b.isNone))

/-- The first end of rim edge `j`. -/
def rimU (q : ℕ) (j : Fin q) : Option (Fin q) := some j

/-- The second end of rim edge `j`. -/
def rimV (q : ℕ) (j : Fin q) : Option (Fin q) := some (finRotate q j)

/-- **The wheel with every rim edge replaced by a path** (`m j + 1` interior vertices on the rim
edge from `j` to `j + 1`). -/
abbrev wheelStrips (q : ℕ) (m : Fin q → ℕ) : SimpleGraph (SubV (Option (Fin q)) (Fin q) m) :=
  subdivG (starG q) (rimU q) (rimV q) m

/-- `ε₀ = 1 / (k (k - 2) (k - 3))`. -/
noncomputable def eps0 (k : ℕ) : ℝ := 1 / ((k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3))

/-- The inverse labelling `ℓ⁻¹`. -/
noncomputable def labInv (ℓ : ℕ → ℕ) (L : Finset ℕ) : ℕ → ℕ := Function.invFunOn ℓ (L : Set ℕ)

/-- A hub-consistent labelling whose rim bijections are of chain type. -/
def HubChainLab (k q : ℕ) (Lh : Finset ℕ) (Lr : Fin q → Finset ℕ) (ℓh : ℕ → ℕ)
    (ℓr : Fin q → ℕ → ℕ) : Prop :=
  Set.BijOn ℓh (Lh : Set ℕ) (range k : Set ℕ) ∧
  (∀ j, Set.BijOn (ℓr j) (Lr j : Set ℕ) (range k : Set ℕ)) ∧
  (∀ j, ∀ c ∈ Lr j, c ∈ Lh → ℓr j c = ℓh c) ∧
  ∀ j, ChainType (Lr j) (Lr (finRotate q j))
    (fun c => labInv (ℓr (finRotate q j)) (Lr (finRotate q j)) (ℓr j c))

/-- **Lemma Φ (statement)**: hub-consistent chain-type labellings exist for all lists. -/
def LemmaPhiHyp (k q : ℕ) : Prop :=
  ∀ (Lh : Finset ℕ) (Lr : Fin q → Finset ℕ), Lh.card = k → (∀ j, (Lr j).card = k) →
    ∃ ℓh ℓr, HubChainLab k q Lh Lr ℓh ℓr

/-- The ratio `s_j = R_j / t_j` of rim strip `j` of `wheelStrips q m`. -/
noncomputable def wheelS (k q : ℕ) (m : Fin q → ℕ) (j : Fin q) : ℝ :=
  coreRatio (starG q) k (rimU q) (rimV q) (fun i => pD k (m i)) (fun i => pA k (m i)) j
    / (pD k (m j) / pA k (m j))

/-- **Lemma R (statement)**: the unequal mass is positive and `s_j ∈ [ρ(1 - ε₀), ρ(1 + ε₀)]`. -/
def WheelRatioHyp (k q : ℕ) (m : Fin q → ℕ) : Prop :=
  ∀ j, 0 < coreNe (starG q) k (rimU q) (rimV q) (fun i => pD k (m i)) (fun i => pA k (m i)) j ∧
    rho k * (1 - eps0 k) ≤ wheelS k q m j ∧ wheelS k q m j ≤ rho k * (1 + eps0 k)

theorem rho_eps_mem_DK {k : ℕ} (hk : 4 ≤ k) {s : ℝ} (h1 : rho k * (1 - eps0 k) ≤ s)
    (h2 : s ≤ rho k * (1 + eps0 k)) : s ∈ DK k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have : 0 < (k : ℝ) - 3 := by linarith
    have : 0 < (k : ℝ) - 2 := by linarith
    positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk3 : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hrho : 0 < rho k := by unfold rho; positivity
  have hp : (2 : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by nlinarith
  have hp2 := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ k)
  have e1 : eps0 k ≤ 1 / ((k : ℝ) - 1) := by
    unfold eps0; rw [div_le_div_iff₀ hd hk1]; nlinarith
  have e2 : eps0 k ≤ 1 / ((k : ℝ) - 3) := by
    unfold eps0; rw [div_le_div_iff₀ hd hk3]; nlinarith
  have r1 : rho k * (1 - 1 / ((k : ℝ) - 1)) = 1 := by
    unfold rho; field_simp; ring
  have r2 : rho k * (1 + 1 / ((k : ℝ) - 3)) = sStar k := by
    unfold rho sStar; field_simp; ring
  have dlo1 : dLo k ≤ 1 := by
    unfold dLo; rw [div_le_one (by linarith)]; linarith
  constructor
  · calc dLo k ≤ 1 := dlo1
      _ = rho k * (1 - 1 / ((k : ℝ) - 1)) := r1.symm
      _ ≤ rho k * (1 - eps0 k) := mul_le_mul_of_nonneg_left (by linarith) hrho.le
      _ ≤ s := h1
  · calc s ≤ rho k * (1 + eps0 k) := h2
      _ ≤ rho k * (1 + 1 / ((k : ℝ) - 3)) := mul_le_mul_of_nonneg_left (by linarith) hrho.le
      _ = sStar k := r2

theorem bijOn_labInv {k : ℕ} {ℓ : ℕ → ℕ} {L : Finset ℕ}
    (hℓ : Set.BijOn ℓ (L : Set ℕ) (range k : Set ℕ)) :
    Set.BijOn (labInv ℓ L) (range k : Set ℕ) (L : Set ℕ) :=
  (hℓ.invOn_invFunOn).symm.bijOn (fun _ ha => Function.invFunOn_mem (hℓ.surjOn ha)) hℓ.mapsTo

theorem labInv_spec {k : ℕ} {ℓ : ℕ → ℕ} {L : Finset ℕ}
    (hℓ : Set.BijOn ℓ (L : Set ℕ) (range k : Set ℕ)) {a : ℕ} (ha : a ∈ range k) :
    labInv ℓ L a ∈ L ∧ ℓ (labInv ℓ L a) = a :=
  ⟨mem_coe.mp (Function.invFunOn_mem (hℓ.surjOn (mem_coe.mpr ha))),
    Function.invFunOn_eq (hℓ.surjOn (mem_coe.mpr ha))⟩

/-- The strip inequality of a rim strip from Theorem CH / CH₁. -/
theorem wheel_strip_SI {k : ℕ} (hk : 4 ≤ k)
    (hR1 : ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t)
    (hCH1 : CH1Hyp k (rho k ^ 2 * (1 + eps0 k))) (mj : ℕ) {s : ℝ}
    (h1 : rho k * (1 - eps0 k) ≤ s) (h2 : s ≤ rho k * (1 + eps0 k)) :
    ChainSI k mj (s * (pD k mj / pA k mj)) := by
  have hs := rho_eps_mem_DK hk h1 h2
  have hk3 : 3 ≤ k := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (dLo_pos hk) hs.1
  have hbase : rho k * phiTop k ≤ rho k ^ 2 * (1 + eps0 k) := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hr1 := rho_ge_one hk3
    have he : 0 ≤ eps0 k := by
      unfold eps0
      have : 0 < (k : ℝ) - 3 := by linarith
      have : 0 < (k : ℝ) - 2 := by linarith
      positivity
    have hpt : phiTop k ≤ rho k := by
      unfold phiTop rho
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    nlinarith
  rcases mj with _ | m'
  · have hr : pD k 0 / pA k 0 = rho k := by rw [pD_zero, pA_zero, rho]
    rw [hr]
    have hr1 := rho_ge_one hk3
    refine hCH1 _ (mul_pos hs0 (by linarith)) ?_
    calc s * rho k ≤ rho k * (1 + eps0 k) * rho k :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = rho k ^ 2 * (1 + eps0 k) := by ring
  · exact ch hk hR1 (hCH1.mono hbase) m' s hs

/-- **Theorem W★ (all rim edges replaced), from its ingredients.** -/
theorem wecc_wheelStrips_of {k q : ℕ} (hk : 4 ≤ k) (m : Fin q → ℕ)
    (hR1 : ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t)
    (hCH1 : CH1Hyp k (rho k ^ 2 * (1 + eps0 k)))
    (hΦ : LemmaPhiHyp k q) (hratio : WheelRatioHyp k q m) :
    WECC (wheelStrips q m) k := by
  intro L hL ω hω
  have hk3 : 3 ≤ k := by omega
  obtain ⟨ℓh, ℓr, hℓh, hℓr, hhub, hchain⟩ :=
    hΦ (L (.inl none)) (fun j => L (.inl (some j))) (hL _) (fun j => hL _)
  set ℓ : Option (Fin q) → ℕ → ℕ := fun a => a.elim ℓh ℓr with hℓdef
  have hℓ : ∀ a, Set.BijOn (ℓ a) (L (.inl a) : Set ℕ) (range k : Set ℕ) := by
    rintro (_ | j)
    · exact hℓh
    · exact hℓr j
  set τ : Fin q → ℕ → ℕ := fun j c =>
    labInv (ℓr (finRotate q j)) (L (.inl (some (finRotate q j)))) (ℓr j c) with hτdef
  have hτ : ∀ j, ∀ c ∈ L (.inl (rimU q j)), τ j c ∈ L (.inl (rimV q j)) ∧
      ℓ (rimV q j) (τ j c) = ℓ (rimU q j) c := by
    intro j c hc
    have ha : ℓr j c ∈ range k := mem_coe.mp ((hℓr j).mapsTo (mem_coe.mpr hc))
    exact labInv_spec (hℓr (finRotate q j)) ha
  refine transport_subdivG (starG q) (rimU q) (rimV q) m hk3 (fun j => (hratio j).1) L hL ω hω
    ℓ hℓ ?_ τ hτ ?_
  · -- consistency on the spokes
    rintro (_ | a) (_ | b) hab c hca hcb
    · exact absurd hab (fun h => h rfl)
    · exact (hhub b c hcb hca).symm
    · exact hhub a c hca hcb
    · exact absurd hab (fun h => h rfl)
  · intro j
    obtain ⟨-, h1, h2⟩ := hratio j
    have hpos : 0 < pD k (m j) / pA k (m j) := div_pos (pD_pos hk3 _) (pA_pos hk3 _)
    have hR : coreRatio (starG q) k (rimU q) (rimV q) (fun i => pD k (m i))
        (fun i => pA k (m i)) j = wheelS k q m j * (pD k (m j) / pA k (m j)) := by
      unfold wheelS
      rw [div_mul_cancel₀ _ hpos.ne']
    rw [hR]
    have hσ : Set.BijOn (τ j) (L (.inl (some j)) : Set ℕ)
        (L (.inl (some (finRotate q j))) : Set ℕ) :=
      (bijOn_labInv (hℓr (finRotate q j))).comp (hℓr j)
    exact wheel_strip_SI hk hR1 hCH1 (m j) h1 h2 _ _ (hL _) (hL _) (τ j) hσ (hchain j)
      (sL m L j) (sω m ω j) (fun _ => hL _) (fun _ => hω _)

end Outerplanar.Wecc
