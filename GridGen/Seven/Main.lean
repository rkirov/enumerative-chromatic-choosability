/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import GridGen.Seven.Pins
import GridGen.Explicit

/-!
# Seven rows at six colours, conditional on column counts

`ColumnCounts` contains only finite-column conditions. It has no width parameter.
The transfer recurrence, numerical certificate, averaging and telescope are proved here
and in the imported files. Constructing the column counts remains open.
-/

namespace GridGen.Seven
open Finset SimpleGraph ListColoring
open scoped SimpleGraph

abbrev V := PathV 6
abbrev H := pathG 6
abbrev Chart := State V → Orbit
abbrev Col := Finset (State V)

def allowed (B : Lists V) (s : State V) : Col := (states H B).filter (Compat s)

def hist (o : Chart) (S : Col) (i : Orbit) : ℤ :=
  ((S.filter fun s => o s = i).card : ℤ)

/-- A census can be reused with arbitrary weights. -/
theorem from_hist {o : Chart} {S : Col} {w : Vec} (hc : hist o S = w) (v : Vec) :
    totalOn S o v = ∑ i, w i * v i := by
  subst w
  unfold totalOn hist
  rw [← sum_fiberwise' S o v]
  simp only [sum_const, nsmul_eq_mul]

def shortTest (o : Chart) (S : Col) (B : Lists V) : Prop :=
  ∀ d, totalOn S o (step (hi d)) ≤ ∑ s ∈ S, totalOn (allowed B s) o (lo d)

/-- Constant columns allow exact comparison on active states. A single change
uses the second alternative after averaging over the preceding column. -/
def sparse (o : Chart) (S : Col) (B : Lists V) : Prop :=
  (∀ s ∈ S, hist o (allowed B s) = mat (o s) ∨ shortTest o {s} B) ∨ shortTest o S B

/-- For two changes use the stronger distance-two bound. Otherwise the
weaker count bound suffices as soon as there are at least three changes. -/
def dense (o : Chart) (S : Col) (B : Lists V) : Prop :=
  ∃ tight : Bool,
    (∀ s ∈ S, tight = true →
      545 * ((allowed B s).card : ℤ) ≤ 1000 * totalOn (allowed B s) o two) ∧
    (if tight then 361775 else 364000) * (S.card : ℤ) ≤
      13 * ∑ s ∈ S, ((allowed B s).card : ℤ)

/-- The one-change check can pay 1200 units per private colour appearing at
a cut endpoint. Each of the two hits has probability at most 4/13. -/
theorem sparse_of_hits {o : Chart} {S : Col} {B : Lists V} (hits : State V → ℤ)
    (hp : 13 * (∑ s ∈ S, hits s) ≤ 8 * S.card)
    (hz : ∀ d s, s ∈ S → step (hi d) (o s) + scale * (850 - 1200 * hits s)
      ≤ totalOn (allowed B s) o (lo d)) : sparse o S B := by
  right
  intro d
  have ha := sum_le_sum (s := S) fun s hs => hz d s hs
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at ha
  change (∑ s ∈ S, step (hi d) (o s)) ≤ _
  unfold scale at ha
  linarith only [ha, hp, Int.natCast_nonneg S.card]

/-- Aggregate the affine lower bound on the successor count. The inputs are
one private-colour hit bound per edge and one pointwise path-count estimate. -/
theorem dense_of_deficits {o : Chart} {S : Col} {B : Lists V}
    (tight : Bool) (μ w : Fin 6 → ℤ) (a : ℤ) (δ : State V → Fin 6 → ℤ)
    (hw : ∀ i, 0 ≤ w i)
    (hm : (if tight then 361775 else 364000) ≤ 13 * a + 5 * ∑ i, w i * μ i)
    (hp : ∀ i, 5 * μ i * S.card ≤ 13 * ∑ s ∈ S, δ s i)
    (hn : ∀ s ∈ S, a + (∑ i, w i * δ s i) ≤ ((allowed B s).card : ℤ))
    (ht : ∀ s ∈ S, tight = true →
      545 * ((allowed B s).card : ℤ) ≤ 1000 * totalOn (allowed B s) o two) :
    dense o S B := by
  refine ⟨tight, ht, ?_⟩
  have h := sum_le_sum hn
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at h
  have hsum : 5 * (∑ i, w i * μ i) * S.card ≤ 13 * ∑ i, ∑ s ∈ S, w i * δ s i := by
    rw [mul_sum, sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hp i) (hw i)]
  linarith only [h, hsum, mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg S.card)]

def sizes (X : Lists V) := ∀ v, (X v).card = 5 ∨ (X v).card = 6

structure ColumnCounts (o : Chart) : Prop where
  initial : hist o (states H (unif 6)) = mult
  transfer : ∀ s ∈ states H (unif 6), hist o (allowed (unif 6) s) = mat (o s)
  first : ∀ X, IsKLists 6 X → hist o (states H X) = mult ∨ 96875 ≤ (states H X).card
  pairTwo : ∀ X, sizes X → 192 * totalOn (states H X) o two ≤ 5 * 49 * (states H X).card
  pairThree : ∀ X, sizes X → 192 * totalOn (states H X) o three ≤ 4 * 49 * (states H X).card
  next : ∀ X B, sizes X → IsKLists 6 B → sparse o (states H X) B ∨ dense o (states H X) B

variable {o : Chart}

theorem ColumnCounts.uniform (h : ColumnCounts o) (n : ℕ) (s : State V)
    (hs : s ∈ states H (unif 6)) : (F H 6 n s : ℤ) = future n (o s) := by
  induction n generalizing s with
  | zero => rw [F_zero, future]; norm_num
  | succ n ih =>
    rw [F_succ, Nat.cast_sum, future]
    change _ = ∑ i, mat (o s) i * future n i
    rw [← from_hist (h.transfer s hs)]
    exact sum_congr rfl fun t ht => ih t (mem_filter.mp ht).1

def ref (o : Chart) (n : ℕ) (s : State V) : ℕ := (future n (o s)).toNat

theorem cast_ref (S : Col) (n : ℕ) :
    (↑(∑ s ∈ S, ref o n s) : ℤ) = totalOn S o (future n) := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun s _ => Int.toNat_of_nonneg ((future_enclosed n).nonneg _)

theorem ColumnCounts.start (h : ColumnCounts o) (X : Lists V) (hX : IsKLists 6 X) (n : ℕ) :
    ∑ s ∈ states H (unif 6), F H 6 n s ≤ ∑ s ∈ states H X, ref o n s := by
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [cast_ref, Nat.cast_sum, sum_congr rfl (h.uniform n)]
  change totalOn (states H (unif 6)) o (future n) ≤ _
  rw [from_hist h.initial]
  rcases h.first X hX with he | hn
  · exact (from_hist he _).symm.le
  · exact start_sum (future_enclosed n) hn (h.pairThree X fun i => Or.inr (hX i))

theorem allowed_eq (B : Lists V) (s : State V) :
    allowed B s = states H (fun v => (B v).erase (s v)) := by
  ext t
  simp only [allowed, mem_filter, mem_states, mem_erase, Compat]
  grind

theorem erased_sizes {B : Lists V} (hB : IsKLists 6 B) (s : State V) :
    sizes (fun v => (B v).erase (s v)) := by
  intro v
  by_cases hx : s v ∈ B v
  · exact Or.inl (by simp [card_erase_of_mem hx, hB v])
  · exact Or.inr (by simp [erase_eq_of_notMem hx, hB v])

theorem ColumnCounts.local_sum (h : ColumnCounts o) (X B : Lists V)
    (hX : sizes X) (hB : IsKLists 6 B) (n : ℕ) :
    ∑ s ∈ states H X, ref o (n+1) s ≤
      ∑ s ∈ states H X, ∑ t ∈ allowed B s, ref o n t := by
  apply Nat.cast_le (α := ℤ) |>.mp
  rw [cast_ref, Nat.cast_sum, future]
  simp_rw [cast_ref]
  have hs (S : Col) (hc : shortTest o S B) :
      totalOn S o (step (future n)) ≤ ∑ s ∈ S, totalOn (allowed B s) o (future n) :=
    sparse_sum (future_enclosed n) _ _ (hc _)
  rcases h.next X B hX hB with (ha|ha) | ⟨tight, hz, hc⟩
  · refine sum_le_sum fun s hmem => ?_
    rcases ha s hmem with he | he
    · rw [from_hist he]; exact le_rfl
    · simpa only [totalOn, sum_singleton] using hs _ he
  · exact hs _ ha
  · refine many_changes (future_enclosed n) tight _ _ (h.pairTwo X hX) ?_ hz hc
    intro s _
    rw [allowed_eq]
    exact h.pairThree _ (erased_sizes hB s)

/-- A width-independent sufficient condition for all seven-row grids at six colours. -/
theorem ecc_of_counts (h : ColumnCounts o) (n : ℕ) : (pathG 6 □ pathG n).ECCAt 6 := by
  have hd : DepthOK H (ref o) 6 1 := by
    intro L hL j s₀ hs₀ i
    unfold Seam
    rw [pathVec_one H L j hs₀, sum_step_mul, sum_ind_compat, sum_ind_compat]
    have he : (cols H L (j+1)).filter (Compat s₀) =
        states H (fun v => (L (j+1) v).erase (s₀ v)) := allowed_eq _ _
    rw [he]
    exact h.local_sum _ _ (erased_sizes (hL _) s₀) (hL _) i
  have hs : ShortOK H (ref o) 6 1 := by
    intro L hL j hj i
    obtain rfl : j = 0 := by omega
    unfold Seam
    rw [vec_zero, sum_step_mul]
    simp only [one_mul]
    exact h.local_sum _ _ (fun v => Or.inr (hL 0 v)) (hL 1) _
  intro M hM
  rw [colConst_eq, col_eq_total_vec]
  refine le_trans (h.start _ (Lof_isKCols hM 0) n) ?_
  exact total_vec_ge_fw H (ref o) (Lof n M) n (fun _ => rfl)
    (fun j _ => allSeams_of_lookback H (ref o) hd hs _ (Lof_isKCols hM) j _)

end GridGen.Seven
