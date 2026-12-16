/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Seven.Cone

/-!
# Bounds from equalities at distances two and three

All weights below are integers. The factor 24000 clears both 49/192 and 545/1000.
`many_changes` compares the sum on the previous column with the sum over extensions.
Its hypotheses only involve unweighted counts, independent of the horizon.
-/
namespace GridGen.Seven
open Finset

def two (i : Orbit) : ℤ := get12 distTwo i
def three (i : Orbit) : ℤ := get12 distThree i
def mult (i : Orbit) : ℤ := get12 multiplicity i

def c (d : Phase) := entry offsets d 0
def e (d : Phase) := entry offsets d 1
def base (d : Phase) := entry offsets d 2
def strong (d : Phase) := entry offsets d 3
def cap (d : Phase) := entry offsets d 4

def budget (d : Phase) := 24000 * cap d + 285 * scale * (5 * 6125)
def rate (d : Phase) (tight : Bool) : ℤ :=
  24000 * (if tight then strong d else base d) - c d * (4 * 6125) +
    (if tight then e d else 0) * 13080

theorem boundChecks : ∀ (d : Phase) (i : Orbit),
    base d ≤ lo d i + c d * three i ∧
    strong d + e d * two i ≤ lo d i + c d * three i := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem capChecks : ∀ (d : Phase) (i : Orbit),
    step (hi d) i ≤ cap d + 285 * scale * two i := by decide +kernel

theorem budgetChecks : ∀ d : Phase, 0 ≤ rate d false ∧ 0 ≤ rate d true ∧
    budget d ≤ 28000 * rate d false ∧ 13 * budget d ≤ 361775 * rate d true ∧
    24000 * (∑ i, mult i * hi d i) ≤ 96875 * rate d false := by decide +kernel

theorem Enclosed.cap {v : Vec} {d : Phase} (h : Enclosed d v) (i : Orbit) :
    scale * step v i ≤ (Seven.cap d + 285 * scale * two i) * v 0 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (capChecks d i) h.1)
  rw [step, step, mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (h.2 j).2 (mat_nonneg i j)]

/-- Number of occurrences of a particular colouring pattern statistic. -/
def totalOn {α : Type*} (S : Finset α) (o : α → Orbit) (v : Vec) : ℤ :=
  ∑ s ∈ S, v (o s)

variable {α β : Type*} {S : Finset α} {o : α → Orbit} {d : Phase} {v : Vec}

theorem cap_sum (h : Enclosed d v)
    (hp : 192 * totalOn S o two ≤ 5 * 49 * S.card) :
    24000 * scale * totalOn S o (step v) ≤ budget d * S.card * v 0 := by
  have t := sum_le_sum (s := S) fun s _ => h.cap (o s)
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at t
  unfold budget totalOn
  unfold totalOn at hp
  unfold scale at *
  linarith only [t, mul_le_mul_of_nonneg_right hp h.1]

theorem rate_sum (h : Enclosed d v) (tight : Bool)
    (hp : 192 * totalOn S o three ≤ 4 * 49 * S.card)
    (hl : tight = true → 545 * (S.card : ℤ) ≤ 1000 * totalOn S o two) :
    rate d tight * S.card * v 0 ≤ 24000 * scale * totalOn S o v := by
  let E := if tight then e d else 0
  let B := if tight then strong d else base d
  have hb (i : Orbit) : B + E * two i ≤ lo d i + c d * three i := by
    cases tight <;> simp [B, E, (boundChecks d i).1, (boundChecks d i).2]
  have t := sum_le_sum (s := S) fun s _ => hb (o s)
  have r := sum_le_sum (s := S) fun s _ => (h.2 (o s)).1
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul] at t r
  have he : E * (545 * S.card) ≤ E * (1000 * totalOn S o two) := by
    cases tight
    · simp [E]
    · exact mul_le_mul_of_nonneg_left (hl rfl) (Int.natCast_nonneg _)
  have hc : 0 ≤ c d := Int.natCast_nonneg _
  have hh : rate d tight * S.card ≤ 24000 * ∑ s ∈ S, lo d (o s) := by
    change (24000 * B - c d * (4 * 6125) + E * 13080) * S.card ≤ _
    unfold totalOn at hp he
    linarith only [t, he, mul_le_mul_of_nonneg_left hp hc]
  unfold totalOn
  linarith only [r, mul_le_mul_of_nonneg_right hh h.1]

theorem many_changes (h : Enclosed d v) (tight : Bool)
    (Y : α → Finset β) (p : β → Orbit)
    (hx : 192 * totalOn S o two ≤ 5 * 49 * S.card)
    (hy : ∀ s ∈ S, 192 * totalOn (Y s) p three ≤ 4 * 49 * (Y s).card)
    (hz : ∀ s ∈ S, tight = true → 545 * ((Y s).card : ℤ) ≤ 1000 * totalOn (Y s) p two)
    (hc : (if tight then 361775 else 364000) * (S.card : ℤ) ≤
      13 * ∑ s ∈ S, ((Y s).card : ℤ)) :
    totalOn S o (step v) ≤ ∑ s ∈ S, totalOn (Y s) p v := by
  have hr : 0 ≤ rate d tight := by
    cases tight
    · exact (budgetChecks d).1
    · exact (budgetChecks d).2.1
  have hb : 13 * budget d ≤ (if tight then 361775 else 364000) * rate d tight := by
    cases tight
    · simpa using (show 13 * budget d ≤ 364000 * rate d false by
        linarith only [(budgetChecks d).2.2.1])
    · exact (budgetChecks d).2.2.2.1
  have ht := sum_le_sum (s := S) fun s hs => rate_sum h tight (hy s hs) (hz s hs)
  simp only [← sum_mul, ← mul_sum] at ht
  have hm : budget d * S.card ≤ rate d tight * ∑ s ∈ S, ((Y s).card : ℤ) := by
    linarith only [mul_le_mul_of_nonneg_left hc hr,
      mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg S.card)]
  have ht' := cap_sum h hx
  unfold scale at ht ht'
  linarith only [ht, ht', mul_le_mul_of_nonneg_right hm h.1]


/-- If the aggregated inequality already holds at opposite sides of the two
enclosures, it holds at every horizon in the phase. Used for one change. -/
theorem sparse_sum (h : Enclosed d v) (Y : α → Finset β) (p : β → Orbit)
    (hc : totalOn S o (step (hi d)) ≤ ∑ s ∈ S, totalOn (Y s) p (lo d)) :
    totalOn S o (step v) ≤ ∑ s ∈ S, totalOn (Y s) p v := by
  have hx : scale * totalOn S o (step v) ≤ totalOn S o (step (hi d)) * v 0 := by
    unfold totalOn step
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (h.2 j).2 (mat_nonneg (o i) j)]
  have hy : (∑ s ∈ S, totalOn (Y s) p (lo d)) * v 0 ≤
      scale * ∑ s ∈ S, totalOn (Y s) p v := by
    unfold totalOn
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun j _ => (h.2 (p j)).1
  unfold scale at hx hy
  linarith only [hx, hy, mul_le_mul_of_nonneg_right hc h.1]

/-- A nonconstant six-list column needs just the cardinality improvement
6·5⁶ + 5⁵ and the distance-three bound. -/
theorem start_sum (h : Enclosed d v) (hn : 96875 ≤ S.card)
    (hp : 192 * totalOn S o three ≤ 4 * 49 * S.card) :
    (∑ i, mult i * v i) ≤ totalOn S o v := by
  have hb := (budgetChecks d).2.2.2.2
  have ha := rate_sum h false hp (by simp)
  have hc : 24000 * (∑ i, mult i * hi d i) ≤ rate d false * S.card := by
    have hn' : (96875 : ℤ) ≤ S.card := by exact_mod_cast hn
    linarith only [hb, mul_le_mul_of_nonneg_left hn' (budgetChecks d).1]
  have hx : scale * (∑ i, mult i * v i) ≤ (∑ i, mult i * hi d i) * v 0 := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hm : 0 ≤ mult i := Int.natCast_nonneg _
    linarith only [mul_le_mul_of_nonneg_left (h.2 i).2 hm]
  unfold scale at hx ha
  linarith only [hx, ha, mul_le_mul_of_nonneg_right hc h.1]

end GridGen.Seven
