/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainFR

/-!
# Chain-type twisted strip inequalities on paths (Theorem CH)

A bijection `σ : S → T` is of *chain type* (`ChainType`) if it has no cycle of length `≥ 2`
inside `S ∩ T`; plain bijections (fixing `S ∩ T`) are of chain type. `ChainSI k m R` is the
strip inequality `SI_σ(R)` for the path with `m + 1` interior vertices, for every chain-type `σ`,
all lists and all weights.

* `CH1Hyp k Rmax` — **Theorem CH₁ as a hypothesis**: `ChainSI k 0 R` for `0 < R ≤ Rmax`;
* `DK k = [(k - 1) / (k + 1), (k - 1) / (k - 3)]` — the range `𝔻_k`, mapped into itself by
  `φ(s) = (k - 1) / (s + k - 2)` (`phiK_mem_DK`);
* `ch_step` — one step of the induction: Lemma FR with `σ' = σ` when the peeled list equals `T`,
  and with a plain `σ'` otherwise (where (R1) pays for the twist);
* `ch` — **Theorem CH**: for `k ≥ 5`, given (R1) on `𝔻_k × [t₂, ρ]` and CH₁ up to
  `ρ (k² - 1) / (k² - 3)`, `ChainSI k (m + 1) (s · t)` holds for every `s ∈ 𝔻_k`, where `t` is
  the ratio `pD / pA` of the path.

In the induction the plain case needs no separate input (the plain inequalities (P1), (P2) of the
note are not used): a plain `σ'` is of chain type, so the induction hypothesis covers it.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §1 (chain type), §4 (Theorem CH), refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`, §1.4 (2026-12 AI research collaboration on this
repository).

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset Real

/-- **Chain type**: `σ` has no cycle of length `≥ 2` inside `S ∩ T`. -/
def ChainType (S T : Finset ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ c ∈ S, ∀ n : ℕ, (∀ j ≤ n, σ^[j] c ∈ S ∧ σ^[j] c ∈ T) → σ^[n + 1] c = c → σ c = c

/-- Plain bijections are of chain type. -/
theorem chainType_of_plain {S T : Finset ℕ} {σ : ℕ → ℕ} (hfix : ∀ c ∈ S, c ∈ T → σ c = c) :
    ChainType S T σ :=
  fun c hc n hj _ => hfix c hc (hj 0 (Nat.zero_le n)).2

/-- Chain-type twisted SI for the path with `m + 1` interior vertices at the ratio `R`. -/
def ChainSI (k m : ℕ) (R : ℝ) : Prop :=
  ∀ S T : Finset ℕ, S.card = k → T.card = k → ∀ σ : ℕ → ℕ,
    Set.BijOn σ (S : Set ℕ) (T : Set ℕ) → ChainType S T σ →
    ∀ (L : Fin (m + 1) → Finset ℕ) (ω : Fin (m + 1) → ℕ → ℝ), (∀ j, (L j).card = k) →
      (∀ j, ∀ e ∈ L j, 0 < ω j e) →
      SI k R S T σ (pathW m L ω) (pD k m) (pA k m) (∏ j, gmean (L j) (ω j))

/-- **Theorem CH₁ (hypothesis form)**: chain-type twisted SI on the one-vertex strip for all
`0 < R ≤ Rmax`. -/
def CH1Hyp (k : ℕ) (Rmax : ℝ) : Prop := ∀ R : ℝ, 0 < R → R ≤ Rmax → ChainSI k 0 R

theorem CH1Hyp.mono {k : ℕ} {R₁ R₂ : ℝ} (h : CH1Hyp k R₂) (hR : R₁ ≤ R₂) : CH1Hyp k R₁ :=
  fun R hR0 hR1 => h R hR0 (hR1.trans hR)

/-- The lower end `(k - 1) / (k + 1)` of `𝔻_k`. -/
noncomputable def dLo (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 1)

/-- `s* = (k - 1) / (k - 3)`, the upper end of `𝔻_k`. -/
noncomputable def sStar (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) - 3)

/-- The range `𝔻_k`. -/
abbrev DK (k : ℕ) : Set ℝ := Set.Icc (dLo k) (sStar k)

/-- The base bound `(k² - 1) / (k² - 3) = φ((k - 1) / (k + 1))`. -/
noncomputable def phiTop (k : ℕ) : ℝ := ((k : ℝ) ^ 2 - 1) / ((k : ℝ) ^ 2 - 3)

theorem dLo_pos {k : ℕ} (hk : 4 ≤ k) : 0 < dLo k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  unfold dLo; apply div_pos <;> linarith

theorem phiK_le_phiTop {k : ℕ} (hk : 4 ≤ k) {s : ℝ} (hs : dLo k ≤ s) : phiK k s ≤ phiTop k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := dLo_pos hk
  unfold phiK phiTop
  unfold dLo at hs h0
  have h1 : 0 < s + (k : ℝ) - 2 := by linarith
  have h2 : 0 < (k : ℝ) ^ 2 - 3 := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  rw [div_le_iff₀ (by linarith)] at hs
  nlinarith

theorem phiK_mem_DK {k : ℕ} (hk : 4 ≤ k) {s : ℝ} (hs : s ∈ DK k) : phiK k s ∈ DK k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 := dLo_pos hk
  have hs0 : 0 < s := lt_of_lt_of_le h0 hs.1
  obtain ⟨hs1, hs2⟩ := hs
  unfold sStar at hs2
  rw [le_div_iff₀ (by linarith)] at hs2
  constructor
  · unfold phiK dLo
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · refine (phiK_le_phiTop hk hs1).trans ?_
    unfold phiTop sStar
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith

/-- **One step of Theorem CH.** -/
theorem ch_step {k m : ℕ} (hk : 4 ≤ k)
    (hR1 : ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t)
    (hprev : ∀ s ∈ DK k, ChainSI k m (phiK k s * (pD k m / pA k m))) :
    ∀ s ∈ DK k, ChainSI k (m + 1) (s * (pD k (m + 1) / pA k (m + 1))) := by
  intro s hs S T hS hT σ hσ hch L ω hL hω
  have hk3 : 3 ≤ k := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (dLo_pos hk) hs.1
  set Lm := L (Fin.last (m + 1)) with hLm
  have hW' : ∀ c ∈ S, ∀ e ∈ Lm, 0 < pathW m (fun j => L j.castSucc) (fun j => ω j.castSucc) c e :=
    fun c _ e _ => pathW_pos hk3 m _ _ (fun j => hL _) (fun j => hω _) c e
  have hγ' : 0 < ∏ j : Fin (m + 1), gmean (L j.castSucc) (ω j.castSucc) :=
    Finset.prod_pos fun j _ => gmean_pos _ _
  -- the bijection for the shorter path
  obtain ⟨σ', hσ', hch', hcase⟩ : ∃ σ' : ℕ → ℕ, Set.BijOn σ' (S : Set ℕ) (Lm : Set ℕ) ∧
      ChainType S Lm σ' ∧
      ((∀ c ∈ S, σ' c = σ c) ∨ (Lm ≠ T ∧ R1Hyp k s (pD k m / pA k m))) := by
    by_cases hLT : Lm = T
    · refine ⟨σ, hLT ▸ hσ, hLT ▸ hch, Or.inl fun _ _ => rfl⟩
    · obtain ⟨σ', hσ', hfix⟩ := exists_bij_fix (S := S) (T := Lm) (hS.trans (hL _).symm)
      exact ⟨σ', hσ', chainType_of_plain hfix,
        Or.inr ⟨hLT, hR1 s hs _ (pRatio_mem hk3 m)⟩⟩
  have hIH := hprev s hs S Lm hS (hL _) σ' hσ' hch' (fun j => L j.castSucc)
    (fun j => ω j.castSucc) (fun j => hL _) (fun j => hω _)
  have hstep := si_step_FR hk3 hs0 (pD_pos hk3 m) (pA_pos hk3 m) hS hT (hL _) hσ hσ' hcase hW' hγ'
    hIH (hω (Fin.last (m + 1)))
  rw [pD_succ, pA_succ, Fin.prod_univ_castSucc]
  exact hstep

theorem rho_mul_phiTop_pos {k : ℕ} (hk : 4 ≤ k) {s : ℝ} (hs : s ∈ DK k) :
    0 < phiK k s * (pD k 0 / pA k 0) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (dLo_pos hk) hs.1
  have h1 : 0 < phiK k s := by unfold phiK; apply div_pos <;> linarith
  exact mul_pos h1 (div_pos (pD_pos (by omega) 0) (pA_pos (by omega) 0))

/-- **Theorem CH**: chain-type twisted SI on every path with at least two interior vertices, at
`s · t` for `s ∈ 𝔻_k`, from (R1) and CH₁. -/
theorem ch {k : ℕ} (hk : 4 ≤ k)
    (hR1 : ∀ s ∈ DK k, ∀ t ∈ Set.Icc (tLo k) (rho k), R1Hyp k s t)
    (hCH1 : CH1Hyp k (rho k * phiTop k)) :
    ∀ m : ℕ, ∀ s ∈ DK k, ChainSI k (m + 1) (s * (pD k (m + 1) / pA k (m + 1)))
  | 0 => ch_step hk hR1 fun s hs => by
      refine hCH1 _ (rho_mul_phiTop_pos hk hs) ?_
      have hr : pD k 0 / pA k 0 = rho k := by rw [pD_zero, pA_zero, rho]
      rw [hr, mul_comm]
      exact mul_le_mul_of_nonneg_left (phiK_le_phiTop hk hs.1)
        (by linarith [rho_ge_one (show 3 ≤ k by omega)])
  | m + 1 => ch_step hk hR1 fun s hs => ch hk hR1 hCH1 m (phiK k s) (phiK_mem_DK hk hs)

end Outerplanar.Wecc
