/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.SevenBounds

/-!
# Removing a vertex of degree three at seven colours

`wecc_of_pairs_seven`: the statement of `wecc_of_pairs` for a vertex `z` of degree three and `k = 7`.
At most two of the three pairs of neighbours are non-adjacent, so there are adjacent neighbours `u`, `v`;
let `w` be the third one. Every non-adjacent pair contains `w`.

* `sum_pairs_le`, `log_H`: the gain of the `H`-term, colour by colour;
* `log_K`: the loss in the term of a pair;
* `Near.finish`: the conclusion from one inequality for every colour;
* `Near.main_zero`, `Near.main_pos`: this inequality if the lists of `u`, `v`, `z` agree, and if not.

See `Outerplanar/Wecc/VertexRemovalSeven.md`, §§2–4. The proof is by Codex; formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.Seven

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {z : V}
  {E : Finset (V × V)} {L : V → Finset ℕ} {ω : V → ℕ → ℝ}

/-! ### The three neighbours -/

/-- The neighbours of `z`: `u` and `v` are adjacent, and every pair of `E` contains `w`. -/
structure Nbrs (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) (E : Finset (V × V)) (u v w : V) :
    Prop where
  eq : G.neighborFinset z = {u, v, w}
  uv : G.Adj u v
  uw : u ≠ w
  vw : v ≠ w
  mem : ∀ b ∈ E, (b.1 = w ∧ (b.2 = u ∨ b.2 = v)) ∨ (b.2 = w ∧ (b.1 = u ∨ b.1 = v))

theorem Nbrs.of_adj (h : Pairs G z E) {u v w : V} (he : G.neighborFinset z = {u, v, w})
    (huv : G.Adj u v) (huw : u ≠ w) (hvw : v ≠ w) : Nbrs G z E u v w := by
  refine ⟨he, huv, huw, hvw, fun b hb => ?_⟩
  have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr (h.adj₁ b hb)
  have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mpr (h.adj₂ b hb)
  have h3 := h.ne b hb
  have h4 := h.nadj b hb
  rw [he] at h1 h2
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at h3 h4 <;>
    first
    | exact absurd rfl h3
    | exact absurd huv h4
    | exact absurd huv.symm h4
    | tauto

theorem exists_nbrs (h : Pairs G z E) (hd : G.degree z = 3) : ∃ u v w, Nbrs G z E u v w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three] at hd
  obtain ⟨x, y, t, hxy, hxt, hyt, he⟩ := hd
  have hm : ∀ {i}, i = x ∨ i = y ∨ i = t → G.Adj z i := fun {i} hi => by
    rw [← SimpleGraph.mem_neighborFinset, he]; simpa using hi
  by_cases a1 : G.Adj x y
  · exact ⟨x, y, t, .of_adj h he a1 hxt hyt⟩
  by_cases a2 : G.Adj x t
  · exact ⟨x, t, y, .of_adj h (by rw [he]; ext; simp; tauto) a2 hxy hyt.symm⟩
  by_cases a3 : G.Adj y t
  · exact ⟨y, t, x, .of_adj h (by rw [he]; ext; simp; tauto) a3 hxy.symm hxt.symm⟩
  exfalso
  have c1 := (h.cover x y (hm (by tauto)) (hm (by tauto)) hxy).resolve_left a1
  have c2 := (h.cover x t (hm (by tauto)) (hm (by tauto)) hxt).resolve_left a2
  have c3 := (h.cover y t (hm (by tauto)) (hm (by tauto)) hyt).resolve_left a3
  have hc := h.card
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_eq_three.mpr
    ⟨x, y, t, hxy, hxt, hyt, rfl⟩] at hc
  have key : ∀ {i j : V}, (i, j) ∈ E ∨ (j, i) ∈ E → s(i, j) ∈ E.image fun b => s(b.1, b.2) := by
    rintro i j (h1 | h1)
    · exact Finset.mem_image.mpr ⟨_, h1, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, h1, Sym2.eq_swap⟩
  have hsub : ({s(x, y), s(x, t), s(y, t)} : Finset (Sym2 V)) ⊆ E.image fun b => s(b.1, b.2) := by
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    exacts [key c1, key c2, key c3]
  have h3 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_eq_three.mpr ⟨s(x, y), s(x, t), s(y, t), by simp [hyt, hxt, Ne.symm],
    by simp [hxy, hxt], by simp [hxy, hxt], rfl⟩] at h3
  omega

variable {u v w : V}

theorem Nbrs.adj (h : Nbrs G z E u v w) : G.Adj z u ∧ G.Adj z v ∧ G.Adj z w := by
  simp only [← SimpleGraph.mem_neighborFinset, h.eq]; simp

theorem Nbrs.sum (h : Nbrs G z E u v w) (g : V → ℝ) :
    ∑ i ∈ G.neighborFinset z, g i = g u + g v + g w := by
  rw [h.eq, Finset.sum_insert (by simp [h.uv.ne, h.uw]), Finset.sum_pair h.vw, add_assoc]

theorem Nbrs.prod (h : Nbrs G z E u v w) (g : V → ℝ) :
    ∏ i ∈ G.neighborFinset z, g i = g u * g v * g w := by
  rw [h.eq, Finset.prod_insert (by simp [h.uv.ne, h.uw]), Finset.prod_pair h.vw, mul_assoc]

theorem Nbrs.degree (h : Nbrs G z E u v w) : G.degree z = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h.eq]
  exact Finset.card_eq_three.mpr ⟨u, v, w, h.uv.ne, h.uw, h.vw, rfl⟩

/-- A colour that is missing at one of the pairs is missing at `w` or at the other end. -/
theorem Nbrs.sum_pairs_le (h : Nbrs G z E u v w) (hE : Pairs G z E) {c : ℕ} (hc : c ∈ L z) {q : ℝ}
    (hq : 0 ≤ q) : ∑ b ∈ E, (if c ∈ Ib L z b then 0 else q)
      ≤ (if c ∈ L u ∧ c ∈ L w then 0 else q) + if c ∈ L v ∧ c ∈ L w then 0 else q := by
  set o : V × V → V := fun b => if b.1 = w then b.2 else b.1 with ho
  set X : V → ℝ := fun i => if c ∈ L i ∧ c ∈ L w then 0 else q with hX
  have hX0 : ∀ i, 0 ≤ X i := fun i => by simp only [hX]; split_ifs; exacts [le_rfl, hq]
  have e1 : ∀ b ∈ E, (if c ∈ Ib L z b then 0 else q) = X (o b) := by
    intro b hb
    have hb' := h.mem b hb
    simp only [hX, ho, Ib, mem_inter, hc, and_true]
    by_cases h1 : b.1 = w
    · simp only [h1, ite_true]
      congr 1
      exact propext and_comm
    · have h2 : b.2 = w := by tauto
      simp only [h1, ite_false, h2]
  have hinj : Set.InjOn o E := by
    intro b hb b' hb' hob
    have m := h.mem b hb
    have m' := h.mem b' hb'
    have huw := h.uw
    have hvw := h.vw
    simp only [ho] at hob
    by_cases h1 : b.1 = w <;> by_cases h2 : b'.1 = w <;> simp only [h1, h2, ite_true, ite_false] at hob
    · exact Prod.ext (h1.trans h2.symm) hob
    · have h3 : b'.2 = w := by tauto
      refine absurd (?_ : (b'.2, b'.1) ∈ E) (hE.asymm _ _ hb')
      rwa [h3, ← hob, ← h1]
    · have h3 : b.2 = w := by tauto
      refine absurd (?_ : (b.2, b.1) ∈ E) (hE.asymm _ _ hb)
      rwa [h3, hob, ← h2]
    · exact Prod.ext hob ((by tauto : b.2 = w).trans (by tauto : b'.2 = w).symm)
  rw [Finset.sum_congr rfl e1, ← Finset.sum_image (f := X) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {u, v}) (fun i hi => ?_)
    fun i _ _ => hX0 i).trans (le_of_eq (Finset.sum_pair h.uv.ne))
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
  have m := h.mem b hb
  have huw := h.uw
  have hvw := h.vw
  simp only [ho, mem_insert, mem_singleton]
  by_cases h1 : b.1 = w
  · simp only [h1, ite_true]
    rcases m with m | m
    · exact m.2
    · rcases m.2 with e | e <;> [exact absurd (e.symm.trans h1) huw; exact absurd (e.symm.trans h1) hvw]
  · simp only [h1, ite_false]; tauto

/-! ### The loss in the term of a pair -/

/-- A sum over the colours of a neighbour outside `Ib`, matched with the colours of `z`. -/
theorem sum_match (hL : ∀ v, (L v).card = 7) (b : V × V) {i : V} (hi : Ib L z b ⊆ L i) {φ : ℕ → ℝ}
    {φ₀ : ℝ} (h0 : ∀ c, c ∉ L z → φ c = φ₀) :
    ∑ c ∈ L i \ Ib L z b, φ c = ∑ c ∈ L z \ Ib L z b, if c ∈ L i then φ c else φ₀ := by
  have e : ∑ c ∈ L i \ Ib L z b, (φ c - φ₀)
      = ∑ c ∈ L z \ Ib L z b, if c ∈ L i then φ c - φ₀ else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun c hc => ?_) fun c hc hc' => ?_
    · have := Finset.mem_filter.mp hc
      exact Finset.mem_sdiff.mpr ⟨this.2, (Finset.mem_sdiff.mp this.1).2⟩
    · have := Finset.mem_sdiff.mp hc
      rw [h0 c fun hcz => hc' (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hcz, this.2⟩, this.1⟩),
        sub_self]
  have e2 : ∑ c ∈ L z \ Ib L z b, (if c ∈ L i then φ c else φ₀)
      = ∑ c ∈ L z \ Ib L z b, ((if c ∈ L i then φ c - φ₀ else 0) + φ₀) :=
    Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  rw [e2, Finset.sum_add_distrib, ← e, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_sdiff_Ib hL b hi, card_sdiff_Ib hL b (Ib_subz b)]
  ring

theorem log_cmp {x s t y : ℝ} (hx : 0 < x) (hs : 0 < s) (ht : 0 < t) (h : t * s ≤ y) :
    Real.log x + Real.log s ≤ -Real.log (t / x) + Real.log y := by
  have h1 := Real.log_le_log (mul_pos ht hs) h
  rw [Real.log_mul ht.ne' hs.ne'] at h1
  rw [Real.log_div ht.ne' hx.ne']
  linarith

/-- The logarithm of the weight of a merged vertex, against `M`. -/
theorem Near.log_K (h : Near G L ω) (hE : Pairs G z E) {b : V × V} (hb : b ∈ E)
    {a : ℝ} (ha : ∀ c, 0 < a - ph L ω z c) :
    -∑ c ∈ L z \ Ib L z b, M a (ω z c)
      ≤ (7 : ℕ) * (Real.log (gmean (L b.1) (ze L ω z 0.04875 a 0.4999 b))
        - Real.log (gmean (L b.2) (ω b.2)) - Real.log (gmean (L z) (ω z))) := by
  set I := Ib L z b with hI
  have hj := hE.adj₂ b hb
  have hl := hE.light b hb
  have ha0 : 0 < a := by
    obtain ⟨c, hc⟩ : (L z).Nonempty := Finset.card_pos.mp (by rw [h.card]; norm_num)
    linarith [ha c, ph_nonneg (z := z) h.pos c]
  -- the merged vertex
  have g1 : ∑ c ∈ L b.1 \ I, Real.log (ze L ω z 0.04875 a 0.4999 b c)
      = ∑ c ∈ L z \ I, if c ∈ L b.1 then Real.log (0.04875 * 0.4999 * (a - ω z c))
          else Real.log (0.04875 * 0.4999 * a) := by
    rw [Finset.sum_congr rfl fun c hc => show Real.log (ze L ω z 0.04875 a 0.4999 b c)
      = Real.log (0.04875 * 0.4999 * (a - ph L ω z c)) by
        rw [ze, ite_eq_right (Finset.mem_sdiff.mp hc).2, h.one]; congr 1; ring,
      sum_match h.card b (Ib_sub₁ b) (φ₀ := Real.log (0.04875 * 0.4999 * a))
        fun c hc => by simp [ph, hc]]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp [ph, (Finset.mem_sdiff.mp hc).1]
  -- the light end
  have g2 : ∑ y ∈ L b.2 \ I, Real.log (ω b.2 y)
      ≤ ∑ c ∈ L z \ I, if c ∈ L b.2 then Real.log 0.25001 else Real.log 0.20001 := by
    refine (Finset.sum_le_sum (g := fun y => if y ∈ L z then Real.log 0.25001 else Real.log 0.20001)
      fun y hy => ?_).trans (le_of_eq ?_)
    · have hy := (Finset.mem_sdiff.mp hy).1
      split_ifs with hyz
      · exact Real.log_le_log (h.pos _ y hy) (h.weight_le (degree_light hj hl) hy)
      · exact Real.log_le_log (h.pos _ y hy) (h.light_le hl hy hyz)
    · rw [sum_match h.card b (Ib_sub₂ b) (φ₀ := Real.log 0.20001) fun c hc => by simp [hc]]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [(Finset.mem_sdiff.mp hc).1]
  -- colour by colour
  have g3 : ∑ c ∈ L z \ I, Real.log (ω z c)
        + ∑ c ∈ L z \ I, (if c ∈ L b.2 then Real.log 0.25001 else Real.log 0.20001)
      ≤ ∑ c ∈ L z \ I, M a (ω z c)
        + ∑ c ∈ L z \ I, if c ∈ L b.1 then Real.log (0.04875 * 0.4999 * (a - ω z c))
          else Real.log (0.04875 * 0.4999 * a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨hcz, hcI⟩ := Finset.mem_sdiff.mp hc
    have hx := h.pos z c hcz
    have hax : 0 < a - ω z c := by simpa [ph, hcz] using ha c
    have m1 : -Real.log (0.04873 * 2 * a / ω z c) ≤ M a (ω z c) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have m2 : -Real.log (0.04873 * 2.5 * (a - ω z c) / ω z c) ≤ M a (ω z c) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnot : ¬ (c ∈ L b.1 ∧ c ∈ L b.2) := fun h' => hcI
      (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr h', hcz⟩)
    split_ifs with h2 h1 h1
    · exact absurd ⟨h1, h2⟩ hnot
    · refine (log_cmp hx (by norm_num) (by positivity) ?_).trans (add_le_add_left m1 _)
      norm_num; linarith
    · refine (log_cmp hx (by norm_num) (by positivity) ?_).trans (add_le_add_left m2 _)
      norm_num; linarith
    · refine (log_cmp hx (by norm_num) (by positivity) ?_).trans (add_le_add_left m1 _)
      norm_num; linarith
  have g4 : ∑ c ∈ I, Real.log (ze L ω z 0.04875 a 0.4999 b c)
      = ∑ c ∈ I, Real.log (ω b.2 c) + ∑ c ∈ I, Real.log (ω z c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ze, ite_eq_left hc,
      Real.log_mul (h.pos _ _ (Ib_sub₂ b hc)).ne' (h.pos _ _ (Ib_subz b hc)).ne']
  rw [mul_sub, mul_sub, log_gmean, log_gmean, log_gmean, h.card, h.card, h.card,
    mul_inv_cancel_left₀ (by norm_num), mul_inv_cancel_left₀ (by norm_num),
    mul_inv_cancel_left₀ (by norm_num), ← Finset.sum_sdiff (Ib_sub₁ (L := L) (z := z) b),
    ← Finset.sum_sdiff (Ib_sub₂ (L := L) (z := z) b),
    ← Finset.sum_sdiff (Ib_subz (L := L) (z := z) b), ← hI, g4, g1]
  linarith

/-! ### The conclusion from an inequality for every colour -/

/-- The factors of the AM–GM step with corrections `θ`. -/
noncomputable def At (L : V → Finset ℕ) (ω : V → ℕ → ℝ) (z : V) (θ : V → ℕ → ℝ) (i : V) (c : ℕ) :
    ℝ := al L ω z 3 c * Real.exp (θ i c)

theorem Near.split (h : Near G L ω) (hE : Pairs G z E) (hd : G.degree z = 3) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : 3 * R < 1) (hr : ∀ c ∈ L z, ω z c ≤ R) {θ : V → ℕ → ℝ}
    (hθ : ∀ f ∈ (del G z).colorings L,
      ∏ i ∈ G.neighborFinset z, At L ω z θ i (f i) ≤ mm G L ω z f) :
    Split G L ω z E 0.05 0.04875 (1 - 2 * R) 0.4999 (At L ω z θ) := by
  have hr' : ∀ c, ph L ω z c ≤ R := fun c => by unfold ph; split_ifs with hc; exacts [hr c hc, hR0]
  refine
    { deg_pos := by omega
      deg_le := hd.le
      dl_pos := by norm_num
      dl_lt := by norm_num
      dl'_pos := by norm_num
      dl'_le := by norm_num
      eta_pos := fun _ => by norm_num
      a_gt := fun c => by linarith [hr' c]
      a_le := fun f i hi => ?_
      A_pos := fun i c => mul_pos (Real.rpow_pos_of_pos ?_ _) (Real.exp_pos _)
      A_le := hθ
      light := fun b hb f => ?_ }
  · have := mm_ge (by omega) hr' f hi
    rw [hd] at this
    norm_num at this
    linarith
  · have := hr' c
    push_cast
    linarith
  · rw [h.one]
    have h1 := Finset.sum_inter_add_sum_sdiff (L b.2) (nbc (del G z) b.2 f) (ω b.2)
    have h2 : ∑ y ∈ L b.2 ∩ nbc (del G z) b.2 f, ω b.2 y ≤ 2 * 0.25001 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun y hy => h.weight_le
        (degree_light (hE.adj₂ b hb) (hE.light b hb)) (Finset.mem_inter.mp hy).1).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans
        ((card_nbc_le _ _ _).trans (hE.light b hb))
    rw [h.one] at h1
    norm_num at h2 ⊢
    linarith

/-- **The conclusion.** The gain at a colour, together with the corrections `ϑ`, has to pay for the
pairs at which it is missing; `g` is what remains. -/
theorem Near.finish (h : Near G L ω) (hE : Pairs G z E) (hN : Nbrs G z E u v w) {R t β : ℝ}
    (hR0 : 0 ≤ R) (hR : 3 * R < 1) (hr : ∀ c ∈ L z, ω z c ≤ R) (ht : 0 < t) {θ : V → ℕ → ℝ}
    (hθ : ∀ f ∈ (del G z).colorings L,
      ∏ i ∈ G.neighborFinset z, At L ω z θ i (f i) ≤ mm G L ω z f) {ϑ g : ℕ → ℝ}
    (hϑ : ∑ c ∈ L z, ϑ c = ∑ i ∈ G.neighborFinset z, ∑ c ∈ L i, θ i c)
    (hg : 0.7 * (1 - t + t * Real.log t) ≤ ∑ c ∈ L z, g c)
    (hmain : ∀ c ∈ L z, (if c ∈ L u ∧ c ∈ L w then 0 else Q t (1 - 2 * R) (ω z c))
        + (if c ∈ L v ∧ c ∈ L w then 0 else Q t (1 - 2 * R) (ω z c)) + g c
      ≤ F β (ω z c) + ((if c ∈ L u then 0 else ell (ω z c)) + (if c ∈ L v then 0 else ell (ω z c))
        + if c ∈ L w then 0 else ell (ω z c)) + ϑ c)
    (hH : WECC (del G z) 7) (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) 7) :
    (G.colConst 7 : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hd := hN.degree
  have hs := h.split hE hd hR0 hR hr hθ
  have en : nn (G.degree z) 7 = 4 := by rw [hd]; norm_num [nn]
  have eM : MM (G.degree z) 7 = 20 := by unfold MM; rw [en]; norm_num
  have hC : 0 ≤ 1 - t + t * Real.log t := by
    have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht) ht.le
    rw [mul_sub, mul_inv_cancel₀ ht.ne'] at h1
    linarith
  set S : V × V → ℝ := fun b => ∑ c ∈ L z \ Ib L z b, M (1 - 2 * R) (ω z c) with hS
  have hS0 : ∀ b, 0 ≤ S b := fun b => Finset.sum_nonneg fun c _ => M_nonneg _ _
  set e : V × V → ℝ := fun b => (7 * (1 - t + t * Real.log t) + t * S b) / 20 with he
  refine assemble (e := e) hE hs (by norm_num) (by rw [en]; norm_num) h.card h.pos (h.one z)
    (fun b _ => ?_) ?_ (fun b hb => ?_) hH hK
  · have := mul_nonneg ht.le (hS0 b)
    simp only [he]; positivity
  · -- the gain of the `H`-term
    rw [en, mul_sub, log_rho hs (by norm_num) h.card, log_gmean, h.card,
      mul_inv_cancel_left₀ (by norm_num)]
    have hp3 : ∀ c, 0 < 1 - 3 * ph L ω z c := fun c => by
      unfold ph; split_ifs with hc
      · linarith [hr c hc]
      · norm_num
    have e1 : ∀ i, ∑ c ∈ L i, Real.log (At L ω z θ i c)
        = ∑ c ∈ L z, (if c ∈ L i then Real.log (1 - 3 * ω z c) / 3 else 0) + ∑ c ∈ L i, θ i c := by
      intro i
      have : ∀ c ∈ L i, Real.log (At L ω z θ i c) = Real.log (1 - 3 * ph L ω z c) / 3 + θ i c := by
        intro c _
        have hp := hp3 c
        unfold At al
        push_cast
        rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_rpow hp]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, sum_list_eq (L := L) (z := z) i
        (fun c hc => by simp [ph, hc])]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [ph, hc]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← hϑ, hN.sum]
    have e2 : ∑ b ∈ E, e b - ∑ b ∈ E, ∑ _c ∈ L z \ Ib L z b, Real.log (1 - 0.05)
        ≤ 0.7 * (1 - t + t * Real.log t)
          + ∑ c ∈ L z, ∑ b ∈ E, if c ∈ Ib L z b then 0 else Q t (1 - 2 * R) (ω z c) := by
      have e3 : ∑ c ∈ L z, ∑ b ∈ E, (if c ∈ Ib L z b then 0 else Q t (1 - 2 * R) (ω z c))
          = ∑ b ∈ E, (t / 20 * S b - ∑ _c ∈ L z \ Ib L z b, Real.log (1 - 0.05)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sdiff_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold Q
        rw [show (1 : ℝ) - 0.05 = 0.95 by norm_num]
        split_ifs <;> first | rfl | (simp_all; done) | ring
      have e4 : ∑ b ∈ E, e b = #E * (7 * (1 - t + t * Real.log t) / 20) + ∑ b ∈ E, t / 20 * S b := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by simp only [he]; ring
      have e5 : (#E : ℝ) ≤ 2 := by
        have := hE.card; rw [hd] at this; exact_mod_cast (by omega : #E ≤ 2)
      have e6 := mul_le_mul_of_nonneg_right e5 (by positivity :
        0 ≤ 7 * (1 - t + t * Real.log t) / 20)
      rw [e3, e4, Finset.sum_sub_distrib]
      linarith
    have e7 := Finset.sum_le_sum fun c hc => hN.sum_pairs_le (L := L) hE hc
      (Q_nonneg ht.le (1 - 2 * R) (ω z c))
    have e8 := Finset.sum_le_sum hmain
    have s1 : ∑ c ∈ L z, (49 / 4 + β) * (ω z c - 1 / 7) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h.one, Finset.sum_const, h.card]; norm_num
    have s2 : ∑ _c ∈ L z, Real.log 4 = 7 * Real.log 4 := by
      rw [Finset.sum_const, h.card, nsmul_eq_mul]; norm_num
    have e9 : ∑ c ∈ L z, (F β (ω z c) + ((if c ∈ L u then 0 else ell (ω z c))
          + (if c ∈ L v then 0 else ell (ω z c)) + if c ∈ L w then 0 else ell (ω z c)))
        = ∑ c ∈ L z, (if c ∈ L u then Real.log (1 - 3 * ω z c) / 3 else 0)
          + ∑ c ∈ L z, (if c ∈ L v then Real.log (1 - 3 * ω z c) / 3 else 0)
          + ∑ c ∈ L z, (if c ∈ L w then Real.log (1 - 3 * ω z c) / 3 else 0)
          - ∑ c ∈ L z, Real.log (ω z c) - ∑ _c ∈ L z, Real.log 4
          + ∑ c ∈ L z, (49 / 4 + β) * (ω z c - 1 / 7) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      unfold F ell
      rw [Real.log_mul (by norm_num) (h.pos z c hc).ne']
      split_ifs <;> ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e8
    rw [Finset.sum_add_distrib (g := ϑ), e9, s1, s2] at e8
    rw [Finset.sum_add_distrib] at e7
    push_cast
    linarith
  · -- the loss of a pair
    have h1 := h.log_K hE hb (a := 1 - 2 * R) hs.a_gt
    have hgi := gmean_pos (L b.1) (ze L ω z 0.04875 (1 - 2 * R) 0.4999 b)
    have hgj := gmean_pos (L b.2) (ω b.2)
    have hgz := gmean_pos (L z) (ω z)
    have h2 := le_log_ratio (by norm_num) hgi hgj hgz h1
    rw [← le_div_iff₀ (mul_pos hgj hgz)]
    set Y := gmean (L b.1) (ze L ω z 0.04875 (1 - 2 * R) 0.4999 b)
      / (gmean (L b.2) (ω b.2) * gmean (L z) (ω z)) with hY
    have hY0 : 0 < Y := div_pos hgi (mul_pos hgj hgz)
    have h3 := Real.log_le_sub_one_of_pos (div_pos hY0 ht)
    rw [Real.log_div hY0.ne' ht.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left
      (by linarith : 1 - S b / (7 : ℕ) - Real.log t ≤ Y / t) ht.le
    rw [mul_div_cancel₀ _ ht.ne'] at h4
    refine le_trans (le_of_eq ?_) h4
    rw [eM]
    simp only [he]
    push_cast
    ring

/-! ### The two cases -/

theorem Near.main_pos (h : Near G L ω) (hE : Pairs G z E) (hN : Nbrs G z E u v w)
    (he : 1 ≤ #(L z \ L u) + #(L z \ L v)) (hH : WECC (del G z) 7)
    (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) 7) :
    (G.colConst 7 : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hd := hN.degree
  obtain ⟨hu, hv, -⟩ := hN.adj
  obtain ⟨ρ, hρ, hr⟩ := h.exists_row hd.le hu hv hN.uv he
  have hR0 : (0 : ℝ) < ρ.R := by exact_mod_cast hρ.R_pos
  have hp : ∀ c, ph L ω z c ≤ ρ.R := fun c => by
    unfold ph; split_ifs with hc; exacts [hr c hc, hR0.le]
  have card_eq : ∀ i, (#(L z \ L i) : ℝ) = ∑ c ∈ L z, if c ∈ L i then (0 : ℝ) else 1 := fun i => by
    rw [Finset.sdiff_eq_filter, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
  refine h.finish hE hN (R := ρ.R) (t := ρ.t) (β := ρ.b) (θ := fun _ _ => 0) (ϑ := fun _ => 0)
    (g := fun c => 0.06 * ((if c ∈ L u then 0 else 1) + if c ∈ L v then 0 else 1) - ρ.d)
    hR0.le hρ.R_lt hr hρ.t_pos (fun f _ => ?_) (by simp) ?_ (fun c hc => ?_) hH hK
  · simp only [At, Real.exp_zero, mul_one]
    have := prod_al_le (G := G) (L := L) (ω := ω) (z := z) (by omega) (fun c => by
      rw [hd]; push_cast; linarith [hp c, hρ.R_lt]) f
    rwa [hd] at this
  · refine hρ.budget.trans (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← card_eq, ← card_eq,
      Finset.sum_const, h.card]
    push_cast; ring
  · have hx := h.pos z c hc
    have hxR := hr c hc
    have p0 := hρ.present _ hx hxR
    have p1 := hρ.one _ hx hxR
    have p2 := hρ.two _ hx hxR
    have q0 := Q_nonneg hρ.t_pos.le (1 - 2 * ρ.R) (ω z c)
    have l0 := ell_nonneg hx.le (by linarith [hρ.R_lt])
    by_cases a1 : c ∈ L u <;> by_cases a2 : c ∈ L v <;> by_cases a3 : c ∈ L w <;>
      simp only [a1, a2, a3, and_self, and_true, and_false, ite_true, ite_false] <;> linarith

/-- The correction at `u` and `v` if their lists agree with that of `z`. -/
noncomputable def Dx (x : ℝ) : ℝ := max 0 (0.022 - Lx x)

theorem Near.main_zero (h : Near G L ω) (hE : Pairs G z E) (hN : Nbrs G z E u v w)
    (eu : L u = L z) (ev : L v = L z) (hH : WECC (del G z) 7)
    (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) 7) :
    (G.colConst 7 : ℝ) * ∏ v, gmean (L v) (ω v) ≤ wZ G L ω := by
  have hd := hN.degree
  obtain ⟨hu, hv, -⟩ := hN.adj
  have hr : ∀ c ∈ L z, ω z c ≤ 0.201 := fun c hc => h.weight_zero hd.le hu hv hN.uv eu ev hc
  have hp : ∀ c, ph L ω z c ≤ 0.201 := fun c => by
    unfold ph; split_ifs with hc; exacts [hr c hc, by norm_num]
  have hp0 : ∀ c, 0 ≤ ph L ω z c := ph_nonneg h.pos
  have hD0 : ∀ x, 0 ≤ Dx x := fun x => le_max_left _ _
  have hDx : ∀ x, 0.022 - Lx x ≤ Dx x := fun x => le_max_right _ _
  set θ : V → ℕ → ℝ := fun i c =>
    if i = w then (if c ∈ L z then 0 else 0.022) else -(Dx (ph L ω z c) / 2) with hθd
  have θu : ∀ c, θ u c = -(Dx (ph L ω z c) / 2) := fun c => by simp [hθd, hN.uw]
  have θv : ∀ c, θ v c = -(Dx (ph L ω z c) / 2) := fun c => by simp [hθd, hN.vw]
  have θw : ∀ c, θ w c = if c ∈ L z then 0 else 0.022 := fun c => by simp [hθd]
  refine h.finish hE hN (R := 0.201) (t := 1) (β := 0) (θ := θ)
    (ϑ := fun c => (if c ∈ L w then 0 else 0.022) - Dx (ω z c)) (g := fun _ => 0)
    (by norm_num) (by norm_num) hr one_pos (fun f _ => ?_) ?_ (by simp) (fun c hc => ?_) hH hK
  · -- the product bound
    have hal : ∀ c, 0 < 1 - 3 * ph L ω z c := fun c => by linarith [hp c]
    rw [hN.prod]
    simp only [At]
    rw [θu, θv, θw]
    by_cases hw : f w ∈ L z
    · have h1 := prod_al_le (G := G) (L := L) (ω := ω) (z := z) (by omega)
        (fun c => by rw [hd]; push_cast; exact hal c) f
      rw [hd, hN.prod] at h1
      refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_right (mul_nonneg (mul_nonneg ?_ ?_) ?_)
        (Real.exp_le_one_iff.mpr (?_ : -(Dx (ph L ω z (f u)) / 2) + -(Dx (ph L ω z (f v)) / 2)
          ≤ 0))).trans h1)
      · rw [ite_eq_left hw, Real.exp_zero, Real.exp_add]; ring
      iterate 3 exact (Real.rpow_pos_of_pos (by push_cast; exact hal _) _).le
      · linarith [hD0 (ph L ω z (f u)), hD0 (ph L ω z (f v))]
    · have e1 : ph L ω z (f w) = 0 := by simp [ph, hw]
      have e2 : al L ω z 3 (f w) = 1 := by simp [al, e1]
      rw [ite_eq_right hw, e2, mm, hN.sum fun i => ph L ω z (f i), e1, one_mul, add_zero]
      set x := ph L ω z (f u) with hx
      set y := ph L ω z (f v) with hy
      have ux := hp (f u)
      have uy := hp (f v)
      have x0 := hp0 (f u)
      have y0 := hp0 (f v)
      rw [← hx] at ux x0
      rw [← hy] at uy y0
      have l1 : ∀ c, Real.log (al L ω z 3 c) = Real.log (1 - 3 * ph L ω z c) / 3 := fun c => by
        unfold al; push_cast; rw [Real.log_rpow (hal c)]; ring
      have ax : 0 < al L ω z 3 (f u) := Real.rpow_pos_of_pos (by push_cast; exact hal _) _
      have ay : 0 < al L ω z 3 (f v) := Real.rpow_pos_of_pos (by push_cast; exact hal _) _
      have hxy : 0 < 1 - (x + y) := by linarith
      rw [← Real.log_le_log_iff (by positivity) hxy, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul ax.ne' (by positivity),
        Real.log_mul ay.ne' (by positivity), Real.log_exp, Real.log_exp, Real.log_exp, l1, l1, ← hx,
        ← hy]
      have h2x : 0 < 1 - 2 * x := by linarith
      have h2y : 0 < 1 - 2 * y := by linarith
      have h1 : Real.log (1 - 2 * x) + Real.log (1 - 2 * y) ≤ 2 * Real.log (1 - (x + y)) := by
        rw [← Real.log_mul h2x.ne' h2y.ne', show (2 : ℝ) * Real.log (1 - (x + y))
          = Real.log ((1 - (x + y)) ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (mul_pos h2x h2y) (by nlinarith [sq_nonneg (x - y)])
      have hDx1 := hDx x
      have hDy1 := hDx y
      unfold Lx at hDx1 hDy1
      linarith
  · -- the sum of the corrections
    have e1 : ∑ c ∈ L z, Dx (ph L ω z c) = ∑ c ∈ L z, Dx (ω z c) :=
      Finset.sum_congr rfl fun c hc => by simp [ph, hc]
    have e2 : ∑ c ∈ L w, (if c ∈ L z then (0 : ℝ) else 0.022)
        = ∑ c ∈ L z, if c ∈ L w then (0 : ℝ) else 0.022 := by
      have : ∀ s t : Finset ℕ, ∑ c ∈ s, (if c ∈ t then (0 : ℝ) else 0.022) = #(s \ t) * 0.022 := by
        intro s t
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sdiff_eq_filter, Finset.sum_filter]
        exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
      rw [this, this, Finset.card_sdiff_comm (by rw [h.card, h.card])]
    rw [hN.sum, Finset.sum_congr rfl fun c _ => θu c, Finset.sum_congr rfl fun c _ => θv c,
      Finset.sum_congr rfl fun c _ => θw c, eu, ev, e2, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_div, e1]
    ring
  · -- colour by colour
    have hx := h.pos z c hc
    have hxR := hr c hc
    have p1 := zero_present hx hxR
    have p2 := zero_slack hx hxR
    have p3 := zero_missing hx hxR
    have p4 := zero_missing_slack hx hxR
    have e : (1 : ℝ) - 2 * 0.201 = 0.598 := by norm_num
    rw [e]
    simp only [eu, ev, hc, true_and, ite_true]
    by_cases a3 : c ∈ L w <;> simp only [a3, ite_true, ite_false] <;> unfold Dx <;>
      rcases max_choice 0 (0.022 - Lx (ω z c)) with m | m <;> rw [m] <;> linarith

/-- **Removing a vertex of degree three at seven colours.** -/
theorem wecc_of_pairs_seven (h : Pairs G z E) (hd : G.degree z = 3) (hH : WECC (del G z) 7)
    (hK : ∀ b ∈ E, WECC (mrg (del G z) b.1 b.2) 7) : WECC G 7 := by
  obtain ⟨u, v, w, hN⟩ := exists_nbrs h hd
  refine wecc_of_normalised hd.le (by omega) (by norm_num) (K := 6.9999) (by norm_num)
    (by norm_num) hH fun L hL ω hω hz hZ hm => ?_
  have hn : Near G L ω := ⟨hL, hω, hz, hZ, hm⟩
  by_cases he : 1 ≤ #(L z \ L u) + #(L z \ L v)
  · exact hn.main_pos h hN he hH hK
  · exact hn.main_zero h hN (hn.list_eq (by omega)) (hn.list_eq (by omega)) hH hK

end Outerplanar.Wecc.VertexRemoval.Seven
