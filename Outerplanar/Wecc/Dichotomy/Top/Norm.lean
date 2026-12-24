/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Outerplanar.Wecc.Dichotomy.Proj

/-!
# Mixed averages and expansions

`Bd θ T f c`: for every proper subset `B` of `T`, the average of `|f|` over the coordinates in `B`
is at most `c * θ ^ |B|`, whatever the other coordinates. These norms are multiplicative:

* `Bd.mul_meet`: for scopes with a common vertex the constants multiply;
* `Bd.mul_disj`: for disjoint scopes one factor `θ` is lost.

`Expn` is a family of functions `h T`, one for each scope, with weights `ω T`; the bound of `h T` is
`ω T * θ * Λ ^ |T ∩ N|` for a fixed set `N` with `θ * Λ ^ |N| ≤ 1`. Under this normalisation the
weights of a product (`conv`) are the products of the weights (`Expn.conv`). The logarithm of
`1 + ∑ T, h T` is again an expansion (`Expn.log`), and the weight of the scopes containing a pair
is estimated in terms of the pair and single weights of `h`.

## Provenance

The mixed averages are those of `Outerplanar/Wecc/TopologicalDichotomy.md`, §4 (Claude, Codex).
The normalisation by `Λ ^ |T ∩ N|`, which replaces the cluster expansion over a batch, is by Claude.
Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {S T T₁ T₂ N Q : Finset V} {f g : (V → Fin k) → ℝ} {θ Λ c c₁ c₂ : ℝ}

/-- Mixed averages over all proper subsets of the scope. -/
def Bd (θ : ℝ) (T : Finset V) (f : (V → Fin k) → ℝ) (c : ℝ) : Prop :=
  ∀ B, B ⊂ T → ∀ x, condE Bᶜ (fun y => |f y|) x ≤ c * θ ^ B.card

theorem condE_nonneg (h : ∀ x, 0 ≤ f x) (S : Finset V) (x : V → Fin k) : 0 ≤ condE S f x :=
  Finset.expect_nonneg fun _ _ => h _

theorem Bd.nonneg (h : Bd θ T f c) (hT : T.Nonempty) : 0 ≤ c := by
  have := h ∅ (empty_ssubset.mpr hT) fun _ => 0
  rw [card_empty, pow_zero, mul_one] at this
  exact (condE_nonneg (fun _ => abs_nonneg _) _ _).trans this

theorem Bd.abs_le (h : Bd θ T f c) (hT : T.Nonempty) (x : V → Fin k) : |f x| ≤ c := by
  have := h ∅ (empty_ssubset.mpr hT) x
  rwa [card_empty, pow_zero, mul_one, compl_empty, condE_univ] at this

theorem Bd.mono (h : Bd θ T f c₁) (hθ : 0 ≤ θ) (hc : c₁ ≤ c₂) : Bd θ T f c₂ := fun B hB x =>
  (h B hB x).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hθ _))

theorem Bd.of_abs_le (h : Bd θ T f c) (hg : ∀ x, |g x| ≤ |f x|) : Bd θ T g c := fun B hB x =>
  (condE_mono hg x).trans (h B hB x)

theorem Bd.zero (hθ : 0 ≤ θ) (hc : 0 ≤ c) : Bd θ T (fun _ : V → Fin k => (0 : ℝ)) c :=
  fun B _ x => by
    simp only [abs_zero, condE_const]
    positivity

theorem Bd.const_mul (h : Bd θ T f c) (a : ℝ) : Bd θ T (fun x => a * f x) (|a| * c) := fun B hB x => by
  simp only [abs_mul]
  rw [condE_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h B hB x) (abs_nonneg a)

theorem Bd.sum {ι : Type} {s : Finset ι} {F : ι → (V → Fin k) → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ s, Bd θ T (F i) (C i)) : Bd θ T (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, C i) :=
  fun B hB x => by
    refine (condE_mono (fun y => abs_sum_le_sum_abs _ _) x).trans ?_
    rw [condE_sum, sum_mul]
    exact sum_le_sum fun i hi => h i hi B hB x

theorem Bd.add (hf : Bd θ T f c₁) (hg : Bd θ T g c₂) : Bd θ T (fun x => f x + g x) (c₁ + c₂) :=
  fun B hB x => by
    refine (condE_mono (fun y => abs_add_le _ _) x).trans ?_
    rw [condE_add, add_mul]
    exact add_le_add (hf B hB x) (hg B hB x)

/-- The average over the whole scope can lose one factor. -/
theorem Bd.full (h : Bd θ T f c) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hT : T.Nonempty) {B : Finset V}
    (hB : B ⊆ T) (x : V → Fin k) : condE Bᶜ (fun y => |f y|) x ≤ c / θ * θ ^ B.card := by
  have hc := h.nonneg hT
  have hcd : c ≤ c / θ := by rw [le_div_iff₀ hθ]; nlinarith
  rcases eq_or_ne B T with rfl | hne
  · obtain ⟨b, hb⟩ := hT
    have hs : B.erase b ⊂ B := erase_ssubset hb
    have e : Bᶜ = Bᶜ ∩ (B.erase b)ᶜ := by
      ext v; simp only [mem_compl, mem_inter, mem_erase, not_and]; tauto
    rw [e, ← condE_condE]
    refine (condE_mono (h _ hs) x).trans ?_
    rw [condE_const, card_erase_of_mem hb]
    have h1 : B.card = B.card - 1 + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨b, hb⟩)).symm
    conv_rhs => rw [h1, pow_succ]
    apply le_of_eq
    field_simp
  · exact (h B (hB.ssubset_of_ne hne) x).trans (mul_le_mul_of_nonneg_right hcd (by positivity))

/-- Averages of a product: each averaged coordinate is charged to one factor. -/
theorem condE_abs_mul_le (hf : Dep T₁ f) {B : Finset V} (h0 : 0 ≤ c₂)
    (h₁ : ∀ x, condE (B ∩ T₁)ᶜ (fun y => |f y|) x ≤ c₁)
    (h₂ : ∀ x, condE (B \ T₁)ᶜ (fun y => |g y|) x ≤ c₂) (x : V → Fin k) :
    condE Bᶜ (fun y => |f y * g y|) x ≤ c₁ * c₂ := by
  have e : Bᶜ = (B ∩ T₁)ᶜ ∩ (B \ T₁)ᶜ := by
    ext v; simp only [mem_compl, mem_inter, mem_sdiff]; tauto
  rw [e, ← condE_condE]
  have hd : Dep (B \ T₁)ᶜ fun y => |f y| :=
    (hf.map _).mono fun v hv => by simp [hv]
  have h3 : ∀ y, condE (B \ T₁)ᶜ (fun y => |f y * g y|) y ≤ c₂ * |f y| := by
    intro y
    simp only [abs_mul]
    rw [hd.condE_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h₂ y) (abs_nonneg _)
  refine (condE_mono h3 x).trans ?_
  rw [condE_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h₁ x) h0

private theorem mul_meet_aux (hθ : 0 ≤ θ) (hf : Dep T₁ f) (h₁ : Bd θ T₁ f c₁) (h₂ : Bd θ T₂ g c₂)
    (hm : (T₁ ∩ T₂).Nonempty) {B : Finset V} (hB : B ⊆ T₁ ∪ T₂) {p : V} (hp : p ∈ T₁) (hpB : p ∉ B)
    (x : V → Fin k) : condE Bᶜ (fun y => |f y * g y|) x ≤ c₁ * c₂ * θ ^ B.card := by
  obtain ⟨r, hr⟩ := hm
  obtain ⟨hr₁, hr₂⟩ := mem_inter.mp hr
  have s₁ : B ∩ T₁ ⊂ T₁ := ⟨inter_subset_right, fun h => hpB (mem_inter.mp (h hp)).1⟩
  have s₂ : B \ T₁ ⊂ T₂ := ⟨fun v hv => (mem_union.mp (hB (mem_sdiff.mp hv).1)).resolve_left
    (mem_sdiff.mp hv).2, fun h => (mem_sdiff.mp (h hr₂)).2 hr₁⟩
  refine (condE_abs_mul_le hf (mul_nonneg (h₂.nonneg ⟨r, hr₂⟩) (pow_nonneg hθ _))
    (h₁ _ s₁) (h₂ _ s₂) x).trans (le_of_eq ?_)
  rw [← card_inter_add_card_sdiff B T₁, pow_add]; ring

/-- **Products of factors with a common vertex.** -/
theorem Bd.mul_meet (hθ : 0 ≤ θ) (hf : Dep T₁ f) (hg : Dep T₂ g) (h₁ : Bd θ T₁ f c₁)
    (h₂ : Bd θ T₂ g c₂) (hm : (T₁ ∩ T₂).Nonempty) :
    Bd θ (T₁ ∪ T₂) (fun x => f x * g x) (c₁ * c₂) := by
  intro B hB x
  obtain ⟨p, hp, hpB⟩ := exists_of_ssubset hB
  rcases mem_union.mp hp with hp | hp
  · exact mul_meet_aux hθ hf h₁ h₂ hm hB.1 hp hpB x
  · have := mul_meet_aux hθ hg h₂ h₁ (by rwa [inter_comm]) (by rw [union_comm]; exact hB.1) hp hpB x
    simp only [mul_comm (g _)] at this
    rwa [mul_comm c₂] at this

private theorem mul_disj_aux (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hf : Dep T₁ f) (h₁ : Bd θ T₁ f c₁)
    (h₂ : Bd θ T₂ g c₂) (hT : T₂.Nonempty) {B : Finset V} (hB : B ⊆ T₁ ∪ T₂) {p : V} (hp : p ∈ T₁)
    (hpB : p ∉ B) (x : V → Fin k) :
    condE Bᶜ (fun y => |f y * g y|) x ≤ c₁ * c₂ / θ * θ ^ B.card := by
  have s₁ : B ∩ T₁ ⊂ T₁ := ⟨inter_subset_right, fun h => hpB (mem_inter.mp (h hp)).1⟩
  have s₂ : B \ T₁ ⊆ T₂ := fun v hv => (mem_union.mp (hB (mem_sdiff.mp hv).1)).resolve_left
    (mem_sdiff.mp hv).2
  refine (condE_abs_mul_le hf (mul_nonneg (div_nonneg (h₂.nonneg hT) hθ.le) (pow_nonneg hθ.le _))
    (h₁ _ s₁) (h₂.full hθ hθ1 hT s₂) x).trans (le_of_eq ?_)
  rw [← card_inter_add_card_sdiff B T₁, pow_add]; ring

/-- **Products in general.** -/
theorem Bd.mul_disj (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hf : Dep T₁ f) (hg : Dep T₂ g) (h₁ : Bd θ T₁ f c₁)
    (h₂ : Bd θ T₂ g c₂) (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) :
    Bd θ (T₁ ∪ T₂) (fun x => f x * g x) (c₁ * c₂ / θ) := by
  intro B hB x
  obtain ⟨p, hp, hpB⟩ := exists_of_ssubset hB
  rcases mem_union.mp hp with hp | hp
  · exact mul_disj_aux hθ hθ1 hf h₁ h₂ hT₂ hB.1 hp hpB x
  · have := mul_disj_aux hθ hθ1 hg h₂ h₁ hT₁ (by rw [union_comm]; exact hB.1) hp hpB x
    simp only [mul_comm (g _)] at this
    rwa [mul_comm c₂] at this

/-- Limits of functions with a uniform bound. -/
theorem Bd.lim {F : ℕ → (V → Fin k) → ℝ} (h : ∀ n, Bd θ T (F n) c)
    (hl : ∀ x, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (f x))) : Bd θ T f c := by
  intro B hB x
  refine le_of_tendsto' (f := fun n => condE Bᶜ (fun y => |F n y|) x) (x := Filter.atTop) ?_
    fun n => h n B hB x
  simp only [condE, Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun y _ => (hl _).abs).div_const _

/-! ### Expansions -/

/-- The parameters of an expansion. -/
structure Par (θ Λ : ℝ) (N : Finset V) : Prop where
  pos : 0 < θ
  one_le : 1 ≤ Λ
  small : θ * Λ ^ N.card ≤ 1

namespace Par

variable (h : Par θ Λ N)
include h

theorem Λ_pos : 0 < Λ := zero_lt_one.trans_le h.one_le

theorem small' {S : Finset V} (hS : S ⊆ N) : θ * Λ ^ S.card ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (card_le_card hS)) h.pos.le).trans h.small

theorem le_one : θ ≤ 1 := by
  have := h.small' (empty_subset N)
  rwa [card_empty, pow_zero, mul_one] at this

end Par

/-- The normalised constant of the scope `T`. -/
noncomputable def cst (θ Λ : ℝ) (N T : Finset V) : ℝ := θ * Λ ^ (T ∩ N).card

theorem Par.cst_pos (h : Par θ Λ N) (T : Finset V) : 0 < cst θ Λ N T :=
  mul_pos h.pos (pow_pos h.Λ_pos _)

theorem Par.cst_le_one (h : Par θ Λ N) (T : Finset V) : cst θ Λ N T ≤ 1 := h.small' inter_subset_right

/-- A family of functions indexed by scopes inside `Q`, with weights. -/
structure Expn (θ Λ : ℝ) (N Q : Finset V) (h : Finset V → (V → Fin k) → ℝ) (ω : Finset V → ℝ) :
    Prop where
  nonneg : ∀ T, 0 ≤ ω T
  dep : ∀ T, Dep T (h T)
  empty : ∀ x, h ∅ x = 0
  supp : ∀ T, ¬ T ⊆ Q → ∀ x, h T x = 0
  bd : ∀ T, Bd θ T (h T) (ω T * cst θ Λ N T)

/-- The product of two families. -/
noncomputable def conv {α : Type} (h h' : Finset V → α → ℝ) (T : Finset V) (x : α) : ℝ :=
  ∑ p : Finset V × Finset V with p.1 ∪ p.2 = T, h p.1 x * h' p.2 x

/-- The product of two weights. -/
noncomputable def convW (ω ω' : Finset V → ℝ) (T : Finset V) : ℝ :=
  ∑ p : Finset V × Finset V with p.1 ∪ p.2 = T, ω p.1 * ω' p.2

theorem sum_convW (ω ω' F : Finset V → ℝ) :
    ∑ T, convW ω ω' T * F T = ∑ T₁, ∑ T₂, ω T₁ * ω' T₂ * F (T₁ ∪ T₂) := by
  simp only [convW, sum_mul]
  rw [← Fintype.sum_prod_type' fun T₁ T₂ => ω T₁ * ω' T₂ * F (T₁ ∪ T₂)]
  rw [← sum_fiberwise univ (fun p : Finset V × Finset V => p.1 ∪ p.2)]
  refine sum_congr rfl fun T _ => sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

theorem sum_conv {α : Type} (h h' : Finset V → α → ℝ) (x : α) :
    ∑ T, conv h h' T x = (∑ T, h T x) * ∑ T, h' T x := by
  have := sum_convW (fun T => h T x) (fun T => h' T x) fun _ => 1
  simp only [mul_one] at this
  rw [sum_mul_sum]
  exact this

variable {h h' : Finset V → (V → Fin k) → ℝ} {ω ω' : Finset V → ℝ}

theorem Expn.conv (hp : Par θ Λ N) (H : Expn θ Λ N Q h ω) (H' : Expn θ Λ N Q h' ω') :
    Expn θ Λ N Q (conv h h') (convW ω ω') where
  nonneg T := sum_nonneg fun p _ => mul_nonneg (H.nonneg _) (H'.nonneg _)
  dep T := Dep.sum fun p hp => by
    have e := (mem_filter.mp hp).2
    exact ((H.dep p.1).mono (e ▸ subset_union_left)).mul ((H'.dep p.2).mono (e ▸ subset_union_right))
  empty x := sum_eq_zero fun p hp => by
    have e := (union_eq_empty.mp (mem_filter.mp hp).2).1
    rw [e, H.empty, zero_mul]
  supp T hT x := sum_eq_zero fun p hp => by
    have e := (mem_filter.mp hp).2
    by_cases h1 : p.1 ⊆ Q
    · rw [H'.supp p.2 (fun h2 => hT (e ▸ union_subset h1 h2)), mul_zero]
    · rw [H.supp p.1 h1, zero_mul]
  bd T := by
    have hθ := hp.pos.le
    unfold Dichotomy.conv convW
    rw [sum_mul]
    refine Bd.sum fun p hpT => ?_
    obtain ⟨T₁, T₂⟩ := p
    obtain rfl : T₁ ∪ T₂ = T := (mem_filter.mp hpT).2
    have hww : 0 ≤ ω T₁ * ω' T₂ := mul_nonneg (H.nonneg _) (H'.nonneg _)
    have hz : Bd θ (T₁ ∪ T₂) (fun _ : V → Fin k => (0 : ℝ)) (ω T₁ * ω' T₂ * cst θ Λ N (T₁ ∪ T₂)) :=
      Bd.zero hθ (mul_nonneg hww (hp.cst_pos _).le)
    rcases T₁.eq_empty_or_nonempty with rfl | n₁
    · simpa only [H.empty, zero_mul] using hz
    rcases T₂.eq_empty_or_nonempty with rfl | n₂
    · simpa only [H'.empty, mul_zero] using hz
    have hcard : (T₁ ∩ N).card + (T₂ ∩ N).card
        = ((T₁ ∪ T₂) ∩ N).card + ((T₁ ∩ T₂) ∩ N).card := by
      rw [← card_union_add_card_inter (T₁ ∩ N) (T₂ ∩ N), ← union_inter_distrib_right]
      congr 2
      ext v; simp only [mem_inter]; tauto
    rcases (T₁ ∩ T₂).eq_empty_or_nonempty with he | hm
    · refine (Bd.mul_disj hp.pos hp.le_one (H.dep _) (H'.dep _) (H.bd _) (H'.bd _) n₁ n₂).mono hθ
        (le_of_eq ?_)
      rw [he, empty_inter, card_empty, add_zero] at hcard
      have := hp.pos.ne'
      unfold cst
      rw [← hcard, pow_add]
      field_simp
    · refine (Bd.mul_meet hθ (H.dep _) (H'.dep _) (H.bd _) (H'.bd _) hm).mono hθ ?_
      have h1 := hp.small' (inter_subset_right : (T₁ ∩ T₂) ∩ N ⊆ N)
      have h2 : cst θ Λ N T₁ * cst θ Λ N T₂
          = cst θ Λ N (T₁ ∪ T₂) * (θ * Λ ^ ((T₁ ∩ T₂) ∩ N).card) := by
        unfold cst
        calc _ = θ * θ * Λ ^ ((T₁ ∩ N).card + (T₂ ∩ N).card) := by rw [pow_add]; ring
          _ = _ := by rw [hcard, pow_add]; ring
      calc ω T₁ * cst θ Λ N T₁ * (ω' T₂ * cst θ Λ N T₂)
          = ω T₁ * ω' T₂ * (cst θ Λ N T₁ * cst θ Λ N T₂) := by ring
        _ ≤ ω T₁ * ω' T₂ * cst θ Λ N (T₁ ∪ T₂) := by
            rw [h2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (hp.cst_pos _).le h1) hww

theorem Expn.abs_le (hp : Par θ Λ N) (H : Expn θ Λ N Q h ω) (T : Finset V) (x : V → Fin k) :
    |h T x| ≤ ω T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [H.empty, abs_zero]; exact H.nonneg _
  · exact ((H.bd T).abs_le hT x).trans (mul_le_of_le_one_right (H.nonneg _) (hp.cst_le_one _))

/-! ### Pair and single weights -/

/-- Membership as a real number. -/
def memb (i : V) (T : Finset V) : ℝ := if i ∈ T then 1 else 0

theorem memb_nonneg (i : V) (T : Finset V) : 0 ≤ memb i T := by unfold memb; split_ifs <;> norm_num

theorem memb_union (i : V) (T₁ T₂ : Finset V) : memb i (T₁ ∪ T₂) ≤ memb i T₁ + memb i T₂ := by
  unfold memb
  by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2]

/-- Total weight. -/
noncomputable def wt₀ (ω : Finset V → ℝ) : ℝ := ∑ T, ω T

/-- Weight of the scopes containing `i`. -/
noncomputable def wt₁ (ω : Finset V → ℝ) (i : V) : ℝ := ∑ T, ω T * memb i T

/-- Weight of the scopes containing `i` and `j`. -/
noncomputable def wt₂ (ω : Finset V → ℝ) (i j : V) : ℝ := ∑ T, ω T * (memb i T * memb j T)

theorem wt₁_nonneg (hω : ∀ T, 0 ≤ ω T) (i : V) : 0 ≤ wt₁ ω i :=
  sum_nonneg fun T _ => mul_nonneg (hω T) (memb_nonneg _ _)

theorem wt₂_nonneg (hω : ∀ T, 0 ≤ ω T) (i j : V) : 0 ≤ wt₂ ω i j :=
  sum_nonneg fun T _ => mul_nonneg (hω T) (mul_nonneg (memb_nonneg _ _) (memb_nonneg _ _))

theorem wt₀_convW : wt₀ (convW ω ω') = wt₀ ω * wt₀ ω' := by
  have := sum_convW ω ω' fun _ => 1
  simp only [mul_one] at this
  rw [wt₀, this, wt₀, wt₀, sum_mul_sum]

theorem wt₁_convW (hω : ∀ T, 0 ≤ ω T) (hω' : ∀ T, 0 ≤ ω' T) (i : V) :
    wt₁ (convW ω ω') i ≤ wt₁ ω i * wt₀ ω' + wt₀ ω * wt₁ ω' i := by
  rw [wt₁, sum_convW, wt₁, wt₀, wt₀, wt₁, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T₁ _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun T₂ _ => ?_
  have := mul_le_mul_of_nonneg_left (memb_union i T₁ T₂) (mul_nonneg (hω T₁) (hω' T₂))
  linarith

theorem wt₂_convW (hω : ∀ T, 0 ≤ ω T) (hω' : ∀ T, 0 ≤ ω' T) (i j : V) :
    wt₂ (convW ω ω') i j ≤ wt₂ ω i j * wt₀ ω' + wt₀ ω * wt₂ ω' i j
      + (wt₁ ω i * wt₁ ω' j + wt₁ ω j * wt₁ ω' i) := by
  rw [wt₂, sum_convW, wt₂, wt₀, wt₀, wt₂, wt₁, wt₁, wt₁, wt₁, sum_mul_sum, sum_mul_sum,
    sum_mul_sum, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T₁ _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T₂ _ => ?_
  have h1 := mul_le_mul (memb_union i T₁ T₂) (memb_union j T₁ T₂) (memb_nonneg _ _)
    (add_nonneg (memb_nonneg _ _) (memb_nonneg _ _))
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hω T₁) (hω' T₂))
  linarith

/-! ### Powers and the logarithm -/

/-- `pw h n` is the `(n + 1)`-st power. -/
noncomputable def pw {α : Type} (h : Finset V → α → ℝ) : ℕ → Finset V → α → ℝ
  | 0 => h
  | n + 1 => conv h (pw h n)

/-- The weights of the powers. -/
noncomputable def pwW (ω : Finset V → ℝ) : ℕ → Finset V → ℝ
  | 0 => ω
  | n + 1 => convW ω (pwW ω n)

theorem Expn.pw (hp : Par θ Λ N) (H : Expn θ Λ N Q h ω) :
    ∀ n, Expn θ Λ N Q (pw h n) (pwW ω n)
  | 0 => H
  | n + 1 => H.conv hp (H.pw hp n)

theorem sum_pw {α : Type} (h : Finset V → α → ℝ) (x : α) (n : ℕ) :
    ∑ T, pw h n T x = (∑ T, h T x) ^ (n + 1) := by
  induction n with
  | zero => rw [pw, zero_add, pow_one]
  | succ n ih => rw [pw, sum_conv, ih, pow_succ' _ (n + 1)]

theorem pwW_nonneg (hω : ∀ T, 0 ≤ ω T) : ∀ n T, 0 ≤ pwW ω n T
  | 0, T => hω T
  | n + 1, _ => sum_nonneg fun _ _ => mul_nonneg (hω _) (pwW_nonneg hω n _)

theorem wt₀_nonneg (hω : ∀ T, 0 ≤ ω T) : 0 ≤ wt₀ ω := sum_nonneg fun T _ => hω T

theorem wt₀_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (n : ℕ) :
    wt₀ (pwW ω n) ≤ (1 / 4) ^ (n + 1) := by
  induction n with
  | zero => simpa [pwW] using h4
  | succ n ih =>
    rw [pwW, wt₀_convW, pow_succ' _ (n + 1)]
    exact mul_le_mul h4 ih (wt₀_nonneg (pwW_nonneg hω n)) (by norm_num)

theorem quarter_pow_le (n : ℕ) : ((1 : ℝ) / 4) ^ (n + 1) ≤ 1 / 4 * (1 / 2) ^ n := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)

theorem wt₁_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (i : V) (n : ℕ) :
    wt₁ (pwW ω n) i ≤ (1 / 2) ^ n * wt₁ ω i := by
  induction n with
  | zero => simp [pwW]
  | succ n ih =>
    have h1 := wt₁_convW hω (pwW_nonneg hω n) i
    have ha := wt₁_nonneg hω i
    have h2 := mul_le_mul_of_nonneg_left ((wt₀_pwW hω h4 n).trans (quarter_pow_le n)) ha
    have h3 : wt₀ ω * wt₁ (pwW ω n) i ≤ 1 / 4 * ((1 / 2) ^ n * wt₁ ω i) :=
      mul_le_mul h4 ih (wt₁_nonneg (pwW_nonneg hω n) i) (by norm_num)
    rw [pwW, pow_succ]
    linarith

theorem wt₂_pwW (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (i j : V) (n : ℕ) :
    wt₂ (pwW ω n) i j ≤ (1 / 2) ^ n * (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j)) := by
  have ha := wt₁_nonneg hω i
  have hb := wt₁_nonneg hω j
  have hs := wt₂_nonneg hω i j
  have hab := mul_nonneg ha hb
  induction n with
  | zero => simp only [pwW, pow_zero, one_mul]; linarith
  | succ n ih =>
    have h1 := wt₂_convW hω (pwW_nonneg hω n) i j
    have h2 := mul_le_mul_of_nonneg_left ((wt₀_pwW hω h4 n).trans (quarter_pow_le n)) hs
    have h3 : wt₀ ω * wt₂ (pwW ω n) i j
        ≤ 1 / 4 * ((1 / 2) ^ n * (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j))) :=
      mul_le_mul h4 ih (wt₂_nonneg (pwW_nonneg hω n) i j) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 j n) ha
    have h6 := mul_le_mul_of_nonneg_left (wt₁_pwW hω h4 i n) hb
    rw [pwW, pow_succ]
    linarith

theorem pwW_le (hω : ∀ T, 0 ≤ ω T) (h4 : wt₀ ω ≤ 1 / 4) (n : ℕ) (T : Finset V) :
    pwW ω n T ≤ (1 / 2) ^ n := by
  have h1 : pwW ω n T ≤ wt₀ (pwW ω n) :=
    single_le_sum (f := pwW ω n) (fun T _ => pwW_nonneg hω n T) (mem_univ T)
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith [wt₀_pwW hω h4 n, quarter_pow_le n]

theorem hasSum_half : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ n) 2 := hasSum_geometric_two

/-- **The logarithm of an expansion.** -/
theorem Expn.log (hp : Par θ Λ N) (H : Expn θ Λ N Q h ω) (h4 : wt₀ ω ≤ 1 / 4) :
    ∃ (Δ : Finset V → (V → Fin k) → ℝ) (Ω : Finset V → ℝ), Expn θ Λ N Q Δ Ω ∧
      (∀ x, 0 < 1 + ∑ T, h T x ∧ ∑ T, Δ T x = Real.log (1 + ∑ T, h T x)) ∧ (∀ T, Ω T ≤ 2) ∧
      ∀ i j, wt₂ Ω i j ≤ 2 * (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j)) := by
  have hω := H.nonneg
  have hsW : ∀ T, Summable fun n => pwW ω n T := fun T =>
    Summable.of_nonneg_of_le (fun n => pwW_nonneg hω n T) (fun n => pwW_le hω h4 n T)
      hasSum_half.summable
  let a : ℕ → Finset V → (V → Fin k) → ℝ := fun n T x => (-1) ^ n / ((n : ℝ) + 1) * Dichotomy.pw h n T x
  have hco : ∀ n : ℕ, |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1 := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos this, div_le_one this]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : ∀ n T x, |a n T x| ≤ pwW ω n T := fun n T x => by
    change |_ * _| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hco n)).trans ((H.pw hp n).abs_le hp T x)
  have hsa : ∀ T x, Summable fun n => a n T x := fun T x =>
    Summable.of_norm_bounded (hsW T) fun n => by rw [Real.norm_eq_abs]; exact ha n T x
  refine ⟨fun T x => ∑' n, a n T x, fun T => ∑' n, pwW ω n T, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun T => tsum_nonneg fun n => pwW_nonneg hω n T
  · intro T x y hxy
    exact tsum_congr fun n => congrArg (fun r => (-1) ^ n / ((n : ℝ) + 1) * r) ((H.pw hp n).dep T x y hxy)
  · intro x
    refine (tsum_congr fun n => ?_).trans tsum_zero
    change _ * _ = _
    rw [(H.pw hp n).empty, mul_zero]
  · intro T hT x
    refine (tsum_congr fun n => ?_).trans tsum_zero
    change _ * _ = _
    rw [(H.pw hp n).supp T hT, mul_zero]
  · intro T
    refine Bd.lim (F := fun m x => ∑ n ∈ range m, a n T x) (fun m => ?_)
      fun x => (hsa T x).hasSum.tendsto_sum_nat
    have h1 : Bd θ T (fun x => ∑ n ∈ range m, a n T x)
        (∑ n ∈ range m, pwW ω n T * cst θ Λ N T) := by
      refine Bd.sum fun n _ => ((H.pw hp n).bd T).of_abs_le fun x => ?_
      change |_ * _| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hco n)
    refine h1.mono hp.pos.le ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right ((hsW T).sum_le_tsum _ fun n _ => pwW_nonneg hω n T)
      (hp.cst_pos T).le
  · intro x
    set X := ∑ T, h T x with hX
    have hX4 : |X| ≤ 1 / 4 :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun T _ => H.abs_le hp T x).trans h4)
    have hX1 := _root_.abs_le.mp hX4
    refine ⟨by linarith, ?_⟩
    have h1 : HasSum (fun n => ∑ T, a n T x) (∑ T, ∑' n, a n T x) :=
      hasSum_sum fun T _ => (hsa T x).hasSum
    have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -X) (by rw [abs_neg]; linarith)).neg
    rw [neg_neg, sub_neg_eq_add] at h2
    refine h1.unique (h2.congr_fun ?_)
    intro n
    change ∑ T, _ * Dichotomy.pw h n T x = _
    rw [← mul_sum, sum_pw, ← hX, neg_pow X (n + 1), pow_succ (-1 : ℝ) n]
    ring
  · exact fun T => hasSum_le (fun n => pwW_le hω h4 n T) (hsW T).hasSum hasSum_half
  · intro i j
    have h1 : HasSum (fun n => wt₂ (pwW ω n) i j) (wt₂ (fun T => ∑' n, pwW ω n T) i j) :=
      hasSum_sum fun T _ => (hsW T).hasSum.mul_right _
    have h2 := hasSum_half.mul_right (wt₂ ω i j + 8 * (wt₁ ω i * wt₁ ω j))
    exact hasSum_le (fun n => wt₂_pwW hω h4 i j n) h1 h2

end Outerplanar.Wecc.Dichotomy
