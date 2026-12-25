/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Top.State

/-!
# The interaction at a vertex is dominated by functions of two labels

Let `F` depend on the coordinates in `S` and let `J j = nm ∅ {a, j} F`. Then

  `|inter a F x| ≤ ∑ j ∈ S \ {a}, gf F a j (x a) (x j)`   (`abs_inter_le_gf`)

with nonnegative functions `gf F a j` of two labels whose averages over **either** label are at most `J j`
(`expect_gf_right`, `expect_gf_left`); in particular `gf F a j ≤ k * J j`. Hence the interaction is small in mean
over the label at `a`, and also in mean over the other labels for **every** law with uniform one-site
marginals, however large its maximum is. The change of the interaction with the label at one vertex `j` is
dominated by `df F a j`, whose average over the label at `a` is at most `J j` (`abs_inter_sub_le`).

## Provenance

`Outerplanar/Wecc/LogTopological.md`, §3 (Codex). The estimates (5), (6) and the bound before (12) there are
all read off from the pointwise domination, which is by Claude. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.Dichotomy

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
  {F : (V → Fin k) → ℝ} {S Q : Finset V} {a j u v : V}

/-- The four labels at `a` and `j`. -/
def lab (a : V) (i i' c c' : Fin k) (e : V × Bool) : Fin k :=
  if e.1 = a then (if e.2 = true then i' else i) else if e.2 = true then c' else c

/-- The largest rectangular difference of `F` with the labels `i, i'` at `a` and `c, c'` at `j`. -/
noncomputable def pr (F : (V → Fin k) → ℝ) (a j : V) (i i' c c' : Fin k) : ℝ :=
  mx ∅ {a, j} F (lab a i i' c c')

theorem pr_nonneg (i i' c c' : Fin k) : 0 ≤ pr F a j i i' c c' := mx_nonneg _

theorem dif_pair (haj : a ≠ j) (x y : V → Fin k) : dif {a, j} F x y
    = F x - F (Function.update x j (y j)) - (F (Function.update x a (y a))
      - F (Function.update (Function.update x a (y a)) j (y j))) := by
  have e1 : ∀ z, dif {j} F z y = F z - F (Function.update z j (y j)) := fun z => by
    have := dif_insert (notMem_empty j) F z y
    rwa [insert_empty_eq, dif_empty, dif_empty] at this
  rw [dif_insert (by simpa using haj), e1, e1]

theorem abs_rect_le (haj : a ≠ j) (x : V → Fin k) (i i' c c' : Fin k) :
    |F (Function.update (Function.update x a i) j c) - F (Function.update (Function.update x a i') j c)
      - (F (Function.update (Function.update x a i) j c')
        - F (Function.update (Function.update x a i') j c'))| ≤ pr F a j i i' c c' := by
  have e := dif_pair (F := F) haj (Function.update (Function.update x a i) j c)
    (Function.update (Function.update x a i') j c')
  have h2 : ∀ l l' m : Fin k, Function.update (Function.update (Function.update x a l) j m) a l'
      = Function.update (Function.update x a l') j m := fun l l' m => by
    rw [Function.update_comm haj.symm, Function.update_idem]
  have h1 : ∀ l l' m m' : Fin k, Function.update (Function.update (Function.update
      (Function.update x a l) j m) a l') j m' = Function.update (Function.update x a l') j m' := by
    intro l l' m m'
    rw [h2, Function.update_idem]
  rw [Function.update_self, Function.update_of_ne haj, Function.update_self, h1, h2,
    Function.update_idem] at e
  have h3 : ∀ p q r s : ℝ, p - q - (r - s) = p - r - (q - s) := fun p q r s => by ring
  rw [h3, ← e]
  refine abs_dif_le_mx (fun v hv => ?_) fun v hv => ?_
  · rcases (by simpa using hv : v = a ∨ v = j) with rfl | rfl
    · simp [haj, lab]
    · simp [haj.symm, lab]
  · rcases (by simpa using hv : v = a ∨ v = j) with rfl | rfl
    · simp [haj, lab]
    · simp [haj.symm, lab]

/-- Both labels at `v` are averaged, those at `u` are fixed. -/
theorem expect_mx_le (huv : u ≠ v) (w : V × Bool → Fin k) :
    𝔼 i, 𝔼 j, mx ∅ {u, v} F (Function.update (Function.update w (v, false) i) (v, true) j)
      ≤ nm ∅ {u, v} F := by
  have h4 : (𝔼 i, 𝔼 j, mx ∅ {u, v} F
      (Function.update (Function.update w (v, false) i) (v, true) j))
      = condE (univ.erase (v, false) ∩ univ.erase (v, true)) (mx ∅ {u, v} F) w := by
    rw [← condE_condE, condE_erase]
    exact expect_congr rfl fun i _ => (condE_erase _ _ _).symm
  rw [h4, (dep_mx ∅ {u, v} F).condE_eq_inter]
  refine condE_le_nm (o := some u) (fun e he => ?_) w
  rw [mem_blk]
  obtain ⟨⟨h5, h6⟩, h7⟩ : (e ≠ (v, false) ∧ e ≠ (v, true)) ∧ (e.1 = u ∨ e.1 = v) := by
    simpa [mem_keep, and_assoc] using he
  rcases h7 with h7 | h7
  · rw [h7]
  · exfalso
    obtain ⟨e1, e2⟩ := e
    obtain rfl : e1 = v := h7
    cases e2
    · exact h5 rfl
    · exact h6 rfl

theorem expect_pr_right (haj : a ≠ j) (i i' : Fin k) :
    𝔼 c, 𝔼 c', pr F a j i i' c c' ≤ nm ∅ {a, j} F := by
  refine le_trans (le_of_eq ?_) (expect_mx_le haj (lab a i i' i i))
  refine expect_congr rfl fun c _ => expect_congr rfl fun c' _ => ?_
  refine dep_mx ∅ {a, j} F _ _ fun e he => ?_
  obtain ⟨e1, e2⟩ := e
  rcases (by simpa [mem_keep] using he : e1 = a ∨ e1 = j) with rfl | rfl
  · cases e2 <;> simp [lab, haj]
  · cases e2 <;> simp [lab, haj.symm]

theorem expect_pr_left (haj : a ≠ j) (c c' : Fin k) :
    𝔼 i, 𝔼 i', pr F a j i i' c c' ≤ nm ∅ {a, j} F := by
  have h := expect_mx_le (F := F) haj.symm (lab j c c' c c)
  rw [pair_comm] at h
  refine le_trans (le_of_eq ?_) h
  refine expect_congr rfl fun i _ => expect_congr rfl fun i' _ => ?_
  refine dep_mx ∅ {a, j} F _ _ fun e he => ?_
  obtain ⟨e1, e2⟩ := e
  rcases (by simpa [mem_keep] using he : e1 = a ∨ e1 = j) with rfl | rfl
  · cases e2 <;> simp [lab]
  · cases e2 <;> simp [lab, haj.symm]

/-- The bound for the change of the label at `j`. -/
noncomputable def df (F : (V → Fin k) → ℝ) (a j : V) (i c c' : Fin k) : ℝ := 𝔼 i', pr F a j i i' c c'

/-- The bound for the interaction. -/
noncomputable def gf (F : (V → Fin k) → ℝ) (a j : V) (i c : Fin k) : ℝ :=
  𝔼 i', 𝔼 c', pr F a j i i' c c'

theorem df_nonneg (i c c' : Fin k) : 0 ≤ df F a j i c c' := expect_nonneg fun _ _ => pr_nonneg _ _ _ _

theorem gf_nonneg (i c : Fin k) : 0 ≤ gf F a j i c :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => pr_nonneg _ _ _ _

theorem expect_df (haj : a ≠ j) (c c' : Fin k) : 𝔼 i, df F a j i c c' ≤ nm ∅ {a, j} F :=
  expect_pr_left haj c c'

theorem expect_gf_right (haj : a ≠ j) (i : Fin k) : 𝔼 c, gf F a j i c ≤ nm ∅ {a, j} F := by
  unfold gf
  rw [expect_comm]
  exact (expect_le_expect fun i' _ => expect_pr_right haj i i').trans (le_of_eq (Fintype.expect_const _))

theorem expect_gf_left (haj : a ≠ j) (c : Fin k) : 𝔼 i, gf F a j i c ≤ nm ∅ {a, j} F := by
  have h : 𝔼 i, gf F a j i c = 𝔼 c', 𝔼 i, 𝔼 i', pr F a j i i' c c' := by
    unfold gf
    rw [expect_comm]
    refine (expect_congr rfl fun i _ => expect_comm _ _ _).trans ?_
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [h]
  exact (expect_le_expect fun c' _ => expect_pr_left haj c c').trans (le_of_eq (Fintype.expect_const _))

theorem le_card_mul_expect {φ : Fin k → ℝ} (h : ∀ i, 0 ≤ φ i) (i : Fin k) : φ i ≤ k * 𝔼 l, φ l := by
  have h1 := single_le_sum (f := φ) (fun l _ => h l) (mem_univ i)
  rwa [← Fintype.card_mul_expect, Fintype.card_fin] at h1

theorem gf_le (haj : a ≠ j) (i c : Fin k) : gf F a j i c ≤ k * nm ∅ {a, j} F :=
  (le_card_mul_expect (gf_nonneg i) c).trans
    (mul_le_mul_of_nonneg_left (expect_gf_right haj i) (Nat.cast_nonneg k))

/-- Changing the coordinates in `Q` one at a time. -/
theorem telescope {g : (V → Fin k) → ℝ} {D : V → Fin k → Fin k → ℝ} (Q : Finset V)
    (hd : ∀ v ∈ Q, ∀ x c c', |g (Function.update x v c) - g (Function.update x v c')| ≤ D v c c')
    (x y : V → Fin k) (hxy : ∀ v ∉ Q, x v = y v) : |g x - g y| ≤ ∑ v ∈ Q, D v (x v) (y v) := by
  induction Q using Finset.induction_on generalizing x with
  | empty =>
    have : x = y := funext fun v => hxy v (notMem_empty _)
    simp [this]
  | @insert v Q hv ih =>
    have h1 := hd v (mem_insert_self _ _) x (x v) (y v)
    rw [Function.update_eq_self] at h1
    have h2 := ih (fun w hw => hd w (mem_insert_of_mem hw)) (Function.update x v (y v)) (by
      intro w hw
      by_cases h : w = v
      · subst w; simp
      · rw [Function.update_of_ne h, hxy w (by simp [h, hw])])
    have h3 : ∑ w ∈ Q, D w (Function.update x v (y v) w) (y w) = ∑ w ∈ Q, D w (x w) (y w) :=
      sum_congr rfl fun w hw => by rw [Function.update_of_ne (by rintro rfl; exact hv hw)]
    rw [h3] at h2
    rw [sum_insert hv]
    linarith [abs_sub_le (g x) (g (Function.update x v (y v))) (g y)]

theorem inter_eq_expect (F : (V → Fin k) → ℝ) (a : V) (x : V → Fin k) : inter a F x
    = 𝔼 i', 𝔼 y, (F x - F (Function.update x a i')
      - (F (Function.update y a (x a)) - F (Function.update y a i'))) := by
  simp only [expect_sub_distrib, Fintype.expect_const]
  rw [inter, eu, una, expect_update a F, expect_comm]

/-- **Domination of the interaction.** -/
theorem abs_inter_le_gf (hF : Dep S F) (a : V) (x : V → Fin k) :
    |inter a F x| ≤ ∑ j ∈ S.erase a, gf F a j (x a) (x j) := by
  have key : ∀ (i' : Fin k) (y : V → Fin k), |F x - F (Function.update x a i')
      - (F (Function.update y a (x a)) - F (Function.update y a i'))|
      ≤ ∑ j ∈ S.erase a, pr F a j (x a) i' (x j) (y j) := by
    intro i' y
    set g : (V → Fin k) → ℝ := fun z => F (Function.update z a (x a)) - F (Function.update z a i') with hg
    set z := (S.erase a).piecewise y x with hz
    have h1 : g y = g z := by
      have h2 : ∀ c, F (Function.update y a c) = F (Function.update z a c) := fun c =>
        hF _ _ fun v hv => by
          by_cases h : v = a
          · subst h; simp
          · rw [Function.update_of_ne h, Function.update_of_ne h, hz,
              piecewise_eq_of_mem _ _ _ (mem_erase.mpr ⟨h, hv⟩)]
      simp only [hg, h2]
    have h3 : g x = F x - F (Function.update x a i') := by simp only [hg, Function.update_eq_self]
    have h4 := telescope (g := g) (D := fun j => pr F a j (x a) i') (S.erase a) (fun j hj w c c' => by
      have hne : a ≠ j := (ne_of_mem_erase hj).symm
      have := abs_rect_le (F := F) hne w (x a) i' c c'
      simp only [hg]
      rwa [Function.update_comm hne.symm, Function.update_comm hne.symm, Function.update_comm hne.symm,
        Function.update_comm hne.symm]) x z fun v hv => by rw [hz, piecewise_eq_of_notMem _ _ _ hv]
    rw [← h1, h3] at h4
    refine h4.trans (le_of_eq (sum_congr rfl fun j hj => ?_))
    rw [hz, piecewise_eq_of_mem _ _ _ hj]
  rw [inter_eq_expect]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun i' _ => (abs_expect_le _ _).trans
    (expect_le_expect fun y _ => key i' y)).trans (le_of_eq ?_))
  unfold gf
  rw [← expect_sum_comm]
  refine expect_congr rfl fun i' _ => ?_
  rw [expect_sum_comm]
  exact sum_congr rfl fun j _ => expect_coord j fun c' => pr F a j (x a) i' (x j) c'

/-- The change of the interaction with one label. -/
theorem abs_inter_sub_le (haj : a ≠ j) (x : V → Fin k) (c c' : Fin k) :
    |inter a F (Function.update x j c) - inter a F (Function.update x j c')| ≤ df F a j (x a) c c' := by
  have e : inter a F (Function.update x j c) - inter a F (Function.update x j c')
      = 𝔼 i', (F (Function.update x j c) - F (Function.update (Function.update x j c) a i')
        - (F (Function.update x j c') - F (Function.update (Function.update x j c') a i'))) := by
    simp only [expect_sub_distrib, Fintype.expect_const]
    rw [inter, inter, Function.update_of_ne haj, Function.update_of_ne haj, eu, eu]
    ring
  rw [e]
  refine (abs_expect_le _ _).trans (expect_le_expect fun i' _ => ?_)
  have := abs_rect_le (F := F) haj x (x a) i' c c'
  rwa [Function.update_eq_self, Function.update_comm haj, Function.update_comm haj] at this

/-- The maximum of the interaction. -/
theorem abs_inter_le_nm (hF : Dep S F) (a : V) (x : V → Fin k) :
    |inter a F x| ≤ k * ∑ j ∈ S.erase a, nm ∅ {a, j} F := by
  rw [mul_sum]
  exact (abs_inter_le_gf hF a x).trans (sum_le_sum fun j hj => gf_le (ne_of_mem_erase hj).symm _ _)

end Outerplanar.Wecc.Dichotomy
