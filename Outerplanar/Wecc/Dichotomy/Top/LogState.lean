/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.History
import Outerplanar.Wecc.Dichotomy.Top.Main

/-!
# The induction for the threshold `t² / log t`

`Hist.cons` adds one vertex to the history of `History.lean`, and `exists_hist` runs along a cell list.
`logEdgeEstimate` is the edge estimate for graphs without a subdivision of `K₂,ₜ`, with the constant
`logC h q = 4 * 10 ^ 6 * h ^ 2 * q`, under the numerical hypotheses `LogNum`.

## Provenance

`Outerplanar/Wecc/LogTopological.md`, §§3–6 (Codex). Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : SimpleGraph V}
  {E : Finset (V × V)} {P : V × V → Fin k → Fin k → ℝ} {a : V → Fin k → ℝ}
  {F : (V → Fin k) → ℝ} {v : V} {m : List V} {t q h : ℕ} {D γ : ℝ}

theorem Law.mono {D' : ℝ} (H : Law E P a m F D γ) (h : D ≤ D') : Law E P a m F D' γ :=
  ⟨H.dep, H.low, fun v hv i => (H.drift v hv i).trans h, H.repr⟩

theorem abs_log_le_one {p : ℝ} (h1 : 1 / 2 ≤ p) (h2 : p ≤ 2) : |Real.log p| ≤ 1 := by
  have h0 : 0 < p := by linarith
  have h3 := Real.log_le_sub_one_of_pos h0
  have h4 := Real.one_sub_inv_le_log_of_pos h0
  have h5 : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith
  rw [abs_le]; constructor <;> linarith

variable {ℓ : V → (V → Fin k) → ℝ} {l : V → V → V → ℝ}

/-- **One more vertex.** -/
theorem Hist.cons (H : Hist G h m F ℓ l) (N : LogNum k h t q) (L : Law E P a m F D γ)
    (hG : ¬ HasTopK2t G t) (hO : Orients G E) (hP : ∀ e ∈ E, Adm k (P e))
    (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) (hn : (v :: m).Nodup)
    (hc : CellList G q (v :: m)) :
    (∀ i, |Real.log (den (una F) v i)| ≤ 1) ∧
      ∃ F' ℓ' l', Law E P a (v :: m) F' (D + 2) (γ + 1) ∧ Hist G h (v :: m) F' ℓ' l' := by
  have hk : (0 : ℝ) < k := k_pos
  have hh := N.h_pos
  have hh2 := N.h_two
  have hz := N.z_pos
  have hr : 0 ≤ rh k h := rh_nonneg
  have hΛ0 := N.scale_ne
  obtain ⟨hvm, hnm⟩ := List.nodup_cons.mp hn
  have hv : v ∈ rest m := mem_rest.mpr hvm
  have f1 := N.fwd hG hn hc
  set M := mat E P v with hM
  set Nb := nbIn G (rest m) v with hNb
  set z := zh k h with hzdef
  have hcard : Nb.card ≤ q := by
    have f2 := (fwd_le hG N.small hn hc).2
    rw [rest_cons, adj_sum] at f2; exact_mod_cast f2
  have hsub : Nb ⊆ (rest m).erase v := fun j hj => mem_erase.mpr (mem_nbIn.mp hj).1
  have hnm1 : ∀ j ∈ (rest m).erase v, nm ∅ {v, j} F ≤ 6 / k * (R G z univ m v j - adjR G v j) :=
    fun j hj => H.nm_le_walk N hv (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  have hΛr : (6 : ℝ) * ((8 * h ^ 3 : ℕ) : ℝ) / k = rh k h := by unfold rh; push_cast; ring
  -- the vertex is wide
  have hW : Wide v (rest m) F M Nb q (h : ℝ) := by
    refine ⟨L.dep, hsub, fun j hj => mat_adm hO hP (mem_nbIn.mp hj).2, hcard, by linarith,
      fun x => (H.abs_inter_le N hG hn hc x).trans N.close, ?_⟩
    have h1 := (sum_le_sum hnm1).trans (le_of_eq (mul_sum _ _ _).symm)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left f1 (show (0 : ℝ) ≤ 6 / k by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * h by positivity)
    have h4 : 2 * (h : ℝ) * (6 / k * (16 * z * q ^ 2)) = 192 * h * z * q ^ 2 / k := by ring
    have := N.mean
    rw [← hzdef] at this
    linarith
  obtain ⟨hs, hI⟩ := L.wide_density hO hP0 ha hv hW
  rw [← hM, ← hNb] at hI
  refine ⟨fun i => abs_log_le_one (hs i).1 (hs i).2, ?_⟩
  set s := den (una F) v with hsdef
  have hs0 : ∀ i, 0 ≤ s i := fun i => by linarith [(hs i).1]
  have L' := L.elim hO hv fun x => by
    rw [← sub_eq_add_neg]; exact (hI x).trans (by norm_num)
  rw [← hM, ← hNb] at L'
  set lg : (V → Fin k) → ℝ := fun x => Real.log (site v s (fac v F M Nb) x) with hlg
  have hdl : Dep (rest (v :: m)) lg := by
    have h1 : lg = fun x => nxt v F M Nb x - eu v F x - Real.log (𝔼 j, Real.exp (una F v j)) := by
      funext x; simp only [nxt, hlg]; ring
    rw [h1, rest_cons]
    have h2 := L'.dep
    rw [rest_cons] at h2
    exact (h2.sub L.dep.eu).sub (dep_const _ _)
  -- the weights
  have hpwu : ∑ i, pwu (8 * h ^ 3) v F i ≤ rh k h * (16 * z * q ^ 2) := by
    have h1 : ∑ i, pwu (8 * h ^ 3) v F i = ∑ w ∈ (rest m).erase v, pw (8 * h ^ 3) F v w := by
      rw [← sum_subset (subset_univ ((rest m).erase v))]
      · exact sum_congr rfl fun w hw => ite_eq_right (ne_of_mem_erase hw)
      · intro w _ hw
        unfold pwu
        split_ifs with h
        · rfl
        · exact pw_eq_zero L.dep fun h' => hw (mem_erase.mpr ⟨h, h'⟩)
    rw [h1]
    refine (sum_le_sum fun w hw => H.pw_le N hv (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left f1 hr
  have hout : 4 * (h : ℝ) * (∑ i, pwu (8 * h ^ 3) v F i
      + q * (4 / k + 6 * ((8 * h ^ 3 : ℕ) : ℝ) / k : ℝ)) ≤ 7 / 32 := by
    rw [hΛr]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hpwu _) (by positivity)) ?_
    exact N.out
  have hsw : ∀ w ∈ rest m, w ≠ v → sw (8 * h ^ 3) F Nb v w ≤ rh k h * R G z univ m v w := by
    intro w hw hwv
    have h1 := H.pw_le N hv hw hwv.symm
    have h2 : (if w ∈ Nb then rh k h else 0) = rh k h * adjR G v w := by
      have : w ∈ Nb ↔ G.Adj v w := by
        rw [hNb, mem_nbIn]; exact ⟨fun h => h.2, fun h => ⟨⟨hwv, hw⟩, h⟩⟩
      unfold adjR
      by_cases h : G.Adj v w
      · rw [ite_eq_left (this.mpr h), ite_eq_left h, mul_one]
      · rw [ite_eq_right fun h' => h (this.mp h'), ite_eq_right h, mul_zero]
    unfold sw
    rw [hΛr, h2, pwu, ite_eq_right hwv]
    linarith
  have hlog : ∀ i ∈ rest (v :: m), ∀ j ∈ rest (v :: m), i ≠ j → pw (8 * h ^ 3) lg i j
      ≤ 1 / (h : ℝ) ^ 2 * pw₃ (8 * h ^ 3) v F i j
        + rh k h * (z * (R G z univ m i v * R G z univ m v j)) := by
    intro i hi j hj hij
    rw [rest_cons] at hi hj
    refine (hW.pw_log_le hs0 (fun i => (hs i).2) hI hout hij).trans ?_
    have h8 : (0 : ℝ) < ((8 * h ^ 3 : ℕ) : ℝ) := by push_cast; positivity
    have h1 := mul_le_mul (hsw i (mem_of_mem_erase hi) (ne_of_mem_erase hi))
      (hsw j (mem_of_mem_erase hj) (ne_of_mem_erase hj)) (sw_nonneg j)
      (mul_nonneg hr (R_nonneg hz.le _ _ _ _))
    rw [div_le_iff₀ h8]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ 264 * (h : ℝ) ^ 2 by positivity)) _).trans (le_of_eq ?_)
    rw [R_comm univ m i v, hzdef]
    unfold rh zh
    push_cast
    field_simp
    ring
  refine ⟨nxt v F M Nb, Function.update ℓ v lg, Function.update l v fun i j => pw₃ (8 * h ^ 3) v F i j,
    L', ?_⟩
  have hne : ∀ b ∈ m, b ≠ v := fun b hb e => hvm (e ▸ hb)
  have hsubr : rest (v :: m) ⊆ rest m := by rw [rest_cons]; exact erase_subset _ _
  refine ⟨fun b i j => ?_, fun i hi j hj hij => ?_, fun u hu x => ?_, fun b hb i hi j hj hij => ?_,
    fun b hb T hT w hw x c c' => ?_⟩
  · by_cases hb : b = v
    · subst hb; rw [Function.update_self]; exact pw₃_nonneg _ _ _ _
    · rw [Function.update_of_ne hb]; exact H.l_nonneg _ _ _
  · have h1 := H.pair i (hsubr hi) j (hsubr hj) hij
    have h2 := pw_nxt_le (8 * h ^ 3) F M Nb v i j
    have h3 := hlog i hi j hj hij
    have h4 : ∑ b ∈ (v :: m).toFinset, Function.update l v (fun i j => pw₃ (8 * h ^ 3) v F i j) b i j
        = pw₃ (8 * h ^ 3) v F i j + ∑ b ∈ m.toFinset, l b i j := by
      rw [List.toFinset_cons, sum_insert (by simpa using hvm), Function.update_self]
      congr 1
      exact sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (hne b (List.mem_toFinset.mp hb))]
    rw [h4, LongWalks.step]
    linarith
  · rw [rest_cons] at hu
    obtain ⟨huv, hum⟩ := mem_erase.mp hu
    have h1 : inter u (nxt v F M Nb) x = inter u (eu v F) x + inter u lg x := by
      have : nxt v F M Nb = fun x => eu v F x
          + ((fun _ => Real.log (𝔼 j, Real.exp (una F v j))) x + lg x) := rfl
      rw [this, inter_add u (eu v F), inter_add u (fun _ => Real.log (𝔼 j, Real.exp (una F v j))),
        inter_const, zero_add]
    have h2 : inter u (eu v F) x = ∑ b ∈ m.toFinset, inter u (condE (rest (v :: m)) (ℓ b)) x := by
      rw [inter_eu huv, eu]
      simp only [H.expand u hum]
      rw [expect_sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [rest_cons, ← eu_condE, inter_eu huv]; rfl
    rw [h1, h2, List.toFinset_cons, sum_insert (by simpa using hvm), Function.update_self, hdl.condE_eq,
      add_comm]
    congr 1
    exact sum_congr rfl fun b hb => by
      rw [Function.update_of_ne (hne b (List.mem_toFinset.mp hb))]
  · by_cases hbv : b = v
    · subst hbv
      rw [Function.update_self, Function.update_self, aft_self]
      exact hlog i hi j hj hij
    · have hbm := (List.mem_cons.mp hb).resolve_left hbv
      rw [Function.update_of_ne hbv, Function.update_of_ne hbv, aft_ne hbv]
      exact H.log b hbm i (hsubr hi) j (hsubr hj) hij
  · by_cases hbv : b = v
    · subst hbv
      rw [Function.update_self, aft_self]
      rw [rest_cons] at hT
      refine (hW.abs_condE_log_sub_le hs0 (fun i => (hs i).2) (fun x => ?_) hT hw x c c').trans ?_
      · linarith [(abs_le.mp (hI x)).1]
      · refine add_le_add_right ?_ _
        have h1 := (sum_le_sum fun j hj => hnm1 j (hT hj)).trans (le_of_eq (mul_sum _ _ _).symm)
        refine (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 56 * h by positivity)).trans (le_of_eq ?_)
        ring
    · have hbm := (List.mem_cons.mp hb).resolve_left hbv
      rw [Function.update_of_ne hbv, aft_ne hbv]
      exact H.osc b hbm T (hT.trans hsubr) w hw x c c'

/-- **The elimination along a cell list.** -/
theorem exists_hist (N : LogNum k h t q) (hG : ¬ HasTopK2t G t) (hO : Orients G E)
    (hP : ∀ e ∈ E, Adm k (P e)) (hP0 : ∀ e ∈ E, ∀ i j, 0 < P e i j) (ha : Balanced E P a) :
    ∀ m : List V, m.Nodup → CellList G q m →
      (∃ F ℓ l, Law E P a m F (2 * m.length) m.length ∧ Hist G h m F ℓ l) ∧
        ∀ v ∈ m, ∀ i, |a v i| ≤ 2 + 4 * m.length
  | [], _, _ => by
    refine ⟨⟨field a, _, _, ?_, Hist.nil a⟩, by simp⟩
    rw [List.length_nil, Nat.cast_zero, mul_zero]
    exact Law.init ha.centred
  | v :: m, hn, hc => by
    obtain ⟨hvm, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨⟨F, ℓ, l, L, H⟩, hB⟩ := exists_hist N hG hO hP hP0 ha m hn' hc.1
    obtain ⟨hden, F', ℓ', l', L', H'⟩ := H.cons N L hG hO hP hP0 ha hn hc
    have hlen : (((v :: m).length : ℕ) : ℝ) = m.length + 1 := by simp
    refine ⟨⟨F', ℓ', l', ?_, H'⟩, fun w hw i => ?_⟩
    · have e2 : (2 * ((v :: m).length : ℕ) : ℝ) = 2 * m.length + 2 := by rw [hlen]; ring
      rw [e2, hlen]
      exact L'
    · rw [hlen]
      rcases List.mem_cons.mp hw with rfl | hw
      · have := abs_field_le' ha.centred (L.drift w (mem_rest.mpr hvm)) hden i
        linarith
      · linarith [hB w hw i]

/-- The constant of the edge estimate. -/
noncomputable def logC (h q : ℕ) : ℝ := 4 * 10 ^ 6 * h ^ 2 * q

/-- **The estimate for positive matrices.** -/
theorem log_cavity_of_pos (N : LogNum k h t (2 * t + 2)) (hqk : 48 * ((2 * t + 2 : ℕ) : ℝ) ≤ k)
    (hC1 : logC h (2 * t + 2) / k ≤ 1 / 500) (hG : ¬ HasTopK2t G t) (hO : Orients G E)
    {e : V × V} (he : e ∈ E) : ∃ B γ : ℝ, 0 < γ ∧ ∀ (P : V × V → Fin k → Fin k → ℝ)
      (a : V → Fin k → ℝ), (∀ e ∈ E, Adm k (P e)) → (∀ e ∈ E, ∀ i j, 0 < P e i j) →
      Balanced E P a → (∀ v i, |a v i| ≤ B) ∧ γ ≤ Zf E P a ∧
        CavityBound E P a e (logC h (2 * t + 2) / k) := by
  obtain ⟨x, y⟩ := e
  have hk0 : (0 : ℝ) < k := k_pos
  have hxy : x ≠ y := hO.ne he
  obtain ⟨l, hn, hl, hc⟩ := exists_elim_order hG {x, y}
  rw [card_pair hxy] at hc
  have hrest : rest l = {x, y} := by ext v; rw [mem_rest, hl, not_not]
  refine ⟨1 + 2 * (2 * l.length + 1), Real.exp (-l.length) * Real.exp (-1), by positivity, ?_⟩
  intro P a hP hP0 ha
  obtain ⟨⟨F, ℓ, w, L, H⟩, hB⟩ := exists_hist N hG hO hP hP0 ha l hn hc
  have hx : x ∈ rest l := by rw [hrest]; simp
  have hy : y ∈ rest l := by rw [hrest]; simp
  have ex : (rest l).erase x = {y} := by
    rw [hrest]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_left h1
    · rintro rfl; exact ⟨hxy.symm, Or.inr rfl⟩
  have ey : (rest l).erase y = {x} := by
    rw [hrest]; ext w; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact h2.resolve_right h1
    · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
  have key : ∀ i ∈ rest l, ∀ j ∈ rest l, i ≠ j → (k : ℝ) * nm ∅ {i, j} F ≤ 48 * zh k h * t := by
    intro i hi j hj hij
    have h1 := H.nm_le_walk N hi hj hij
    have h2 := R_le hG N.small hn hc hij (mem_rest.mp hi) (mem_rest.mp hj)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ 8 * zh k h * t by linarith) (show (0 : ℝ) ≤ 6 / k by positivity))) hk0.le
    refine h3.trans (le_of_eq ?_)
    field_simp; ring
  refine cavity_of_state hO he hrest hP hP0 ha (L.mono (by linarith : _ ≤ 2 * (l.length : ℝ) + 1))
    (β := 48 * zh k h * t) (q := 2 * t + 2) (C := logC h (2 * t + 2))
    (fun v hv i => (hB v hv i).trans (by linarith)) (fun z => ?_) (fun z => ?_) (by omega) hqk ?_ hC1
  · refine (abs_inter_le_nm L.dep x z).trans ?_
    rw [ex, sum_singleton]
    exact key x hx y hy hxy
  · refine (abs_inter_le_nm L.dep y z).trans ?_
    rw [ey, sum_singleton]
    exact key y hy x hx hxy.symm
  · have hh : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (by linarith [N.h_two])
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have e : 4 * (2 * (2 * (48 * zh k h * t) + 16 * ((2 * t + 2 : ℕ) : ℝ) / k) + 48 * zh k h * t)
        = (1520640 * h ^ 2 * t + 128 * (2 * t + 2)) / k := by
      unfold zh; push_cast; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hk0.le
    unfold logC
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) ht]

/-- **The edge estimate for graphs without a subdivision of `K₂,ₜ`.** -/
theorem logEdgeEstimate (N : LogNum k h t (2 * t + 2)) (hqk : 48 * ((2 * t + 2 : ℕ) : ℝ) ≤ k)
    (hC1 : logC h (2 * t + 2) / k ≤ 1 / 500) (hG : ¬ HasTopK2t G t) (hO : Orients G E) :
    EdgeEstimate E k (logC h (2 * t + 2)) :=
  edgeEstimate_of_pos fun _ he => log_cavity_of_pos N hqk hC1 hG hO he

end Outerplanar.Wecc.Dichotomy
