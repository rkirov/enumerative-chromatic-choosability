/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.WheelSpokeCases
import Outerplanar.Wecc.WheelMain

/-!
# Theorem W★ with a replaced spoke

For `k ≥ 4` and `q = p + 2 ≥ 3` rim vertices, the wheel in which every rim edge and the spoke to
the last rim vertex are replaced by paths (`wheelSpoke p m`) is weighted `k`-ECC, given the
certificate statements `WStarCert k` (the same as without the spoke).

* `spokeFacts` — Lemma R′ for the spoke: its ratio lies in `𝔻_k`;
* `rim_ratio` — Lemma R′ for the rim strips: `s_j ∈ [(k - 1)/(k + 1), ρ (1 + ε₀)]`;
* `rim_strip_SI`, `spoke_SI` — the strip inequalities from Theorem CH, Theorem CH₁ and (for the
  one-vertex spoke) `si_one`;
* `wecc_wheelSpoke` — **Theorem W★ with a replaced spoke**;
* `wecc_wheelSpoke_core` — the same with pendant vertices, ears on edges (arbitrary
  `xy`-outerplanar strips), hanging cliques and hanging weighted `k`-ECC blocks.

## Provenance

`ai_research_notes/k24free/FABLE_CHAINS.md`, §5 (Theorem W★, "the same holds if in addition one
spoke is replaced by an arbitrary strip"), with Lemma R′ of
`ai_research_notes/k24free/FABLE_WHEELS.md` §5.1; refereed CORRECT in
`ai_research_notes/k24free/REFEREE_CHAINS.md` and
`ai_research_notes/k24free/REFEREE_WHEELS.md` (2026-12 AI research collaboration on this
repository). The spoke strip here is handled by Theorem CH (plain bijections are of chain type)
for `m ≥ 1` and by `si_one` for the one-vertex spoke.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc

open Finset

/-- The ratio `s_i = R_i / t_i` of edge `i` of `wheelSpoke p m`. -/
noncomputable def spokeS (k : ℕ) {p : ℕ} (m : Option (Fin (p + 2)) → ℕ)
    (i : Option (Fin (p + 2))) : ℝ :=
  coreRatio (starS p) k (spU p) (spV p) (spDf k m) (spAf k m) i / (pD k (m i) / pA k (m i))

section Facts

variable {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p) (m : Option (Fin (p + 2)) → ℕ)
include hk hp

/-- **Lemma R′, the spoke.** -/
theorem spokeFacts :
    0 < coreNe (starS p) k (spU p) (spV p) (spDf k m) (spAf k m) none ∧ spokeS k m none ∈ DK k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := nK_eq (k := k) (by omega)
  have hQ := facOK_Q hk hp m
  have hFpl := facOK_strip (k := k) (by omega) (nK k) (m (some (Fin.last p).castSucc))
  have hFl := facOK_strip (k := k) (by omega) (nK k) (m (some (Fin.last (p + 1))))
  have hy := rs_ge_one hk hQ
  have hAsp := pA_pos (by omega : 3 ≤ k) (m none)
  have hDsp := pD_pos (by omega : 3 ≤ k) (m none)
  have hEq := spokeEq_mass (k := k) (spDf k m) (spAf k m)
  have hNe := spokeNe_mass (k := k) (spDf k m) (spAf k m)
  rw [prod3] at hNe
  simp only [JIp.mul_a, JIp.mul_d] at hNe
  rw [qJI] at hEq
  have hpl := hFpl.2.1
  have hl := hFl.2.1
  have hepl := hFpl.1
  have hel := hFl.1
  have hdQ := hQ.1
  unfold spokeS coreRatio
  rw [hEq, hNe]
  generalize (∏ i : Fin p, rimF (nK k) (spDf k m) (spAf k m) i.castSucc.castSucc).a = qa
    at hy ⊢
  generalize (∏ i : Fin p, rimF (nK k) (spDf k m) (spAf k m) i.castSucc.castSucc).d = qd
    at hy hdQ ⊢
  change (k : ℝ) - 2 ≤ (rimF (nK k) (spDf k m) (spAf k m) (Fin.last p).castSucc).a at hpl
  change (rimF (nK k) (spDf k m) (spAf k m) (Fin.last p).castSucc).d = 1 ∨
    (rimF (nK k) (spDf k m) (spAf k m) (Fin.last p).castSucc).d = -1 at hepl
  change (k : ℝ) - 2 ≤ (rimF (nK k) (spDf k m) (spAf k m) (Fin.last (p + 1))).a at hl
  change (rimF (nK k) (spDf k m) (spAf k m) (Fin.last (p + 1))).d = 1 ∨
    (rimF (nK k) (spDf k m) (spAf k m) (Fin.last (p + 1))).d = -1 at hel
  generalize (rimF (nK k) (spDf k m) (spAf k m) (Fin.last p).castSucc).a = a at hpl ⊢
  generalize (rimF (nK k) (spDf k m) (spAf k m) (Fin.last p).castSucc).d = e at hepl ⊢
  generalize (rimF (nK k) (spDf k m) (spAf k m) (Fin.last (p + 1))).a = a' at hl ⊢
  generalize (rimF (nK k) (spDf k m) (spAf k m) (Fin.last (p + 1))).d = e' at hel ⊢
  rw [hn] at hy ⊢
  dsimp only [spDf, spAf]
  have hTid : ((k : ℝ) - 1) * (((k : ℝ) - 1) * (((k : ℝ) - 1) * qa * a + qa * e + a * qd) * a'
      + (((k : ℝ) - 1) * qa * a + qa * e + a * qd) * e' + a' * (qd * e) + qd * e * e')
      = (((k : ℝ) - 1) * qa + qd) * (((k : ℝ) - 1) * a + e) * (((k : ℝ) - 1) * a' + e')
        + ((k : ℝ) - 2) * (e * e' * qd) := by ring
  obtain ⟨hT0, hmem⟩ := spoke_ratio_bounds hk hpl hl hepl hel hdQ hy hTid
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨mul_pos (by positivity) (mul_pos (mul_pos hAsp hk1) hT0), ?_⟩
  convert hmem using 1
  field_simp

/-- **Lemma R′, the rim strips.** -/
theorem rim_ratio (j : Fin (p + 2)) :
    0 < coreNe (starS p) k (spU p) (spV p) (spDf k m) (spAf k m) (some j) ∧
      dLo k ≤ spokeS k m (some j) ∧ spokeS k m (some j) ≤ rho k * (1 + eps0 k) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn := nK_eq (k := k) (by omega)
  obtain ⟨aR, dR, BE, BN, hEq, hNe, hdR, haR, hBN, hup, hlo⟩ := rimFacts hk hp m j
  have hAsp := pA_pos (by omega : 3 ≤ k) (m none)
  have hDsp := pD_pos (by omega : 3 ≤ k) (m none)
  have hAj := pA_pos (by omega : 3 ≤ k) (m (some j))
  have hDj := pD_pos (by omega : 3 ≤ k) (m (some j))
  obtain ⟨hpos, hlo', hhi⟩ := rim_ratio_bounds hk hAsp hDsp hAj hDj hdR haR hBN hup hlo
  have e2 : (k : ℝ) - 1 - 1 = (k : ℝ) - 2 := by ring
  rw [hn, e2] at hNe
  rw [hn] at hEq
  have hk0 : (0 : ℝ) < k := by linarith
  have hs : spokeS k m (some j)
      = ((k : ℝ) - 1) * (pA k (m none) * ((k : ℝ) - 1) * (pD k (m (some j)) * (aR + dR))
          + pD k (m none) * BE)
        / (pA k (m none) * ((k : ℝ) - 1) * (pA k (m (some j)) * ((k : ℝ) - 2) * aR)
          + pD k (m none) * BN) / (pD k (m (some j)) / pA k (m (some j))) := by
    unfold spokeS coreRatio
    rw [hEq, hNe, mul_div_assoc, mul_div_mul_left _ _ hk0.ne', ← mul_div_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hNe]; positivity
  · rw [hs]; exact hlo'
  · rw [hs]; exact hhi

end Facts

/-! ### The strip inequalities -/

theorem rho_eps_le_sStar {k : ℕ} (hk : 4 ≤ k) : rho k * (1 + eps0 k) ≤ sStar k := by
  have he : 0 ≤ eps0 k := by
    unfold eps0
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 < (k : ℝ) - 3 := by linarith
    have : 0 < (k : ℝ) - 2 := by linarith
    positivity
  have hr : 0 ≤ rho k := le_trans zero_le_one (rho_ge_one (by omega))
  exact (rho_eps_mem_DK hk (s := rho k * (1 + eps0 k))
    (mul_le_mul_of_nonneg_left (by linarith) hr) le_rfl).2

/-- The strip inequality of a rim strip with `s ∈ [(k - 1)/(k + 1), ρ (1 + ε₀)]`. -/
theorem rim_strip_SI {k : ℕ} (hk : 4 ≤ k) (hcert : WStarCert k) (mj : ℕ) {s : ℝ}
    (h1 : dLo k ≤ s) (h2 : s ≤ rho k * (1 + eps0 k)) :
    ChainSI k mj (s * (pD k mj / pA k mj)) := by
  have hk3 : 3 ≤ k := by omega
  have hs : s ∈ DK k := ⟨h1, h2.trans (rho_eps_le_sStar hk)⟩
  have hs0 : 0 < s := lt_of_lt_of_le (dLo_pos hk) h1
  have hr1 := rho_ge_one hk3
  have he : 0 ≤ eps0 k := by
    unfold eps0
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 < (k : ℝ) - 3 := by linarith
    have : 0 < (k : ℝ) - 2 := by linarith
    positivity
  have hbase : rho k * phiTop k ≤ rho k ^ 2 * (1 + eps0 k) := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hpt : phiTop k ≤ rho k := by
      unfold phiTop rho
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    nlinarith
  rcases mj with _ | m'
  · have hr : pD k 0 / pA k 0 = rho k := by rw [pD_zero, pA_zero, rho]
    rw [hr]
    refine hcert.2 _ (mul_pos hs0 (by linarith)) ?_
    calc s * rho k ≤ rho k * (1 + eps0 k) * rho k :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = rho k ^ 2 * (1 + eps0 k) := by ring
  · exact ch hk hcert.1 (hcert.2.mono hbase) m' s hs

theorem rho_sStar_le {k : ℕ} (hk : 4 ≤ k) : rho k * sStar k ≤ 5 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  rw [rho, sStar, div_mul_div_comm, div_le_iff₀ (by positivity)]
  nlinarith

/-- The strip inequality of the spoke (a plain bijection) with `s ∈ 𝔻_k`. -/
theorem spoke_SI {k : ℕ} (hk : 4 ≤ k) (hcert : WStarCert k) (msp : ℕ) {s : ℝ}
    (hs : s ∈ DK k) {S T : Finset ℕ} (hS : S.card = k) (hT : T.card = k) {τ : ℕ → ℕ}
    (hτ : Set.BijOn τ (S : Set ℕ) (T : Set ℕ)) (hτI : ∀ c ∈ S, c ∈ T → τ c = c)
    (L : Fin (msp + 1) → Finset ℕ) (ω : Fin (msp + 1) → ℕ → ℝ) (hL : ∀ j, (L j).card = k)
    (hω : ∀ j, ∀ e ∈ L j, 0 < ω j e) :
    SI k (s * (pD k msp / pA k msp)) S T τ (pathW msp L ω) (pD k msp) (pA k msp)
      (∏ j, gmean (L j) (ω j)) := by
  have hk3 : 3 ≤ k := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (dLo_pos hk) hs.1
  have hr1 := rho_ge_one hk3
  have hbase : rho k * phiTop k ≤ rho k ^ 2 * (1 + eps0 k) := by
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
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
  rcases msp with _ | m'
  · have hR : s * (pD k 0 / pA k 0) = s * rho k := by rw [pD_zero, pA_zero, rho]
    rw [hR, Fin.prod_univ_one, pathW_zero, pD_zero, pA_zero]
    unfold SI lamA
    refine si_one (Or.inr ⟨hk, ?_⟩) (by positivity) hS hT (hL 0) τ hτ hτI (hω 0)
    calc s * rho k ≤ sStar k * rho k := mul_le_mul_of_nonneg_right hs.2 (by linarith)
      _ = rho k * sStar k := by ring
      _ ≤ 5 := rho_sStar_le hk
  · exact ch hk hcert.1 (hcert.2.mono hbase) m' s hs S T hS hT τ hτ
      (chainType_of_plain hτI) L ω hL hω

/-! ### The theorem -/

/-- **Theorem W★ with a replaced spoke**: for `k ≥ 4` and `p + 2 ≥ 3` rim vertices, the wheel
with every rim edge and the spoke to the last rim vertex replaced by paths is weighted `k`-ECC,
given the certificate statements. -/
theorem wecc_wheelSpoke {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p) (m : Option (Fin (p + 2)) → ℕ)
    (hcert : WStarCert k) : WECC (wheelSpoke p m) k := by
  intro L hL ω hω
  have hk3 : 3 ≤ k := by omega
  obtain ⟨ℓh, ℓr, hℓh, hℓr, hhub, hchain⟩ :=
    lemmaPhi k (p + 2) (L (.inl none)) (fun j => L (.inl (some j))) (hL _) (fun j => hL _)
  set ℓ : Option (Fin (p + 2)) → ℕ → ℕ := fun a => a.elim ℓh ℓr with hℓdef
  have hℓ : ∀ a, Set.BijOn (ℓ a) (L (.inl a) : Set ℕ) (range k : Set ℕ) := by
    rintro (_ | j)
    · exact hℓh
    · exact hℓr j
  set τ : Option (Fin (p + 2)) → ℕ → ℕ := fun i c =>
    labInv (ℓ (spV p i)) (L (.inl (spV p i))) (ℓ (spU p i) c) with hτdef
  have hτ : ∀ i, ∀ c ∈ L (.inl (spU p i)), τ i c ∈ L (.inl (spV p i)) ∧
      ℓ (spV p i) (τ i c) = ℓ (spU p i) c := by
    intro i c hc
    have ha : ℓ (spU p i) c ∈ range k := mem_coe.mp ((hℓ _).mapsTo (mem_coe.mpr hc))
    exact labInv_spec (hℓ (spV p i)) ha
  refine transport_subdivG (starS p) (spU p) (spV p) m hk3 ?_ L hL ω hω ℓ hℓ ?_ τ hτ ?_
  · rintro (_ | j)
    · exact (spokeFacts hk hp m).1
    · exact (rim_ratio hk hp m j).1
  · rintro (_ | a) (_ | b) hab c hca hcb
    · exact absurd hab.1 (fun h => h rfl)
    · exact (hhub b c hcb hca).symm
    · exact hhub a c hca hcb
    · exact absurd hab.1 (fun h => h rfl)
  · rintro (_ | j)
    · have hpos : 0 < pD k (m none) / pA k (m none) := div_pos (pD_pos hk3 _) (pA_pos hk3 _)
      have hR : coreRatio (starS p) k (spU p) (spV p) (fun i => pD k (m i))
          (fun i => pA k (m i)) none = spokeS k m none * (pD k (m none) / pA k (m none)) :=
        (div_mul_cancel₀ _ hpos.ne').symm
      have hσ : Set.BijOn (τ none) (L (.inl none) : Set ℕ)
          (L (.inl (some (Fin.last (p + 1)))) : Set ℕ) :=
        (bijOn_labInv (hℓr _)).comp hℓh
      have hplain : ∀ c ∈ L (.inl none), c ∈ L (.inl (some (Fin.last (p + 1)))) →
          τ none c = c := by
        intro c hcS hcT
        change labInv (ℓr (Fin.last (p + 1))) (L (.inl (some (Fin.last (p + 1))))) (ℓh c) = c
        rw [← hhub _ c hcT hcS]
        exact (hℓr _).injOn.leftInvOn_invFunOn (mem_coe.mpr hcT)
      rw [hR]
      exact spoke_SI hk hcert (m none) (spokeFacts hk hp m).2 (hL _) (hL _) hσ hplain
        (sL m L none) (sω m ω none) (fun _ => hL _) (fun _ => hω _)
    · obtain ⟨-, h1, h2⟩ := rim_ratio hk hp m j
      have hpos : 0 < pD k (m (some j)) / pA k (m (some j)) :=
        div_pos (pD_pos hk3 _) (pA_pos hk3 _)
      have hR : coreRatio (starS p) k (spU p) (spV p) (fun i => pD k (m i))
          (fun i => pA k (m i)) (some j)
          = spokeS k m (some j) * (pD k (m (some j)) / pA k (m (some j))) :=
        (div_mul_cancel₀ _ hpos.ne').symm
      have hσ : Set.BijOn (τ (some j)) (L (.inl (some j)) : Set ℕ)
          (L (.inl (some (finRotate (p + 2) j))) : Set ℕ) :=
        (bijOn_labInv (hℓr (finRotate (p + 2) j))).comp (hℓr j)
      rw [hR]
      exact rim_strip_SI hk hcert (m (some j)) h1 h2 _ _ (hL _) (hL _) (τ (some j)) hσ
        (hchain j) (sL m L (some j)) (sω m ω (some j)) (fun _ => hL _) (fun _ => hω _)

end Outerplanar.Wecc

namespace Outerplanar

open Finset Wecc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem W★ with a replaced spoke, with decorations**: a graph obtained from an induced copy
of `wheelSpoke p m` (`p + 2 ≥ 3` rim vertices) by pendant vertices, ears on edges, hanging cliques
and hanging weighted `k`-ECC blocks is weighted `k`-ECC (`k ≥ 4`), given the certificate
statements. -/
theorem wecc_wheelSpoke_core {k p : ℕ} (hk : 4 ≤ k) (hp : 1 ≤ p) (m : Option (Fin (p + 2)) → ℕ)
    (hcert : WStarCert k)
    (φ : SubV (Option (Fin (p + 2))) (Option (Fin (p + 2))) m → V)
    (hφ : Function.Injective φ) (hadj : ∀ a b, G.Adj (φ a) (φ b) ↔ (wheelSpoke p m).Adj a b)
    (hext : EarBlockExt G 1 k (univ.image φ) univ) : WECC G k :=
  wecc_of_core G (wheelSpoke p m) hk (wecc_wheelSpoke hk hp m hcert) φ hφ hadj (.inl none) hext

end Outerplanar
