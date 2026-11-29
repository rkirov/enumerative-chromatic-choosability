/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.Conn

/-!
# Shortest walks through a set (Lemma SW)

An *indexed walk through `W` from `u` to `v` of length `m`* (`IsWalkThrough`) is `c : ℕ → V` with
`c 0 = u`, `c (m + 1) = v`, `c k ~ c (k + 1)` for `k ≤ m`, `c k ∈ W` for `1 ≤ k ≤ m`, and
`m ≥ 1`.

* `exists_walkThrough`: if `W` is connected and `u`, `v` are attached to `W`, such a walk exists;
* `IsWalkThrough.splice`: cutting out a detour gives a shorter walk;
* `exists_chordless_walkThrough` (**Lemma SW**): if moreover `u ≠ v` and `u, v ∉ W`, a walk of
  minimum length is chordless and injective on `[0, m + 1]`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §2, Step 2 (Fable subagent,
refereed by Claude, 2026-11-29).

Formalized by Claude.
-/

namespace Outerplanar

open Relation

variable {V : Type} {H : SimpleGraph V}

/-- An indexed walk through `W` from `u` to `v` with `m ≥ 1` interior vertices. -/
structure IsWalkThrough (H : SimpleGraph V) (W : Set V) (u v : V) (m : ℕ) (c : ℕ → V) :
    Prop where
  one_le : 1 ≤ m
  start : c 0 = u
  stop : c (m + 1) = v
  adj : ∀ k ≤ m, H.Adj (c k) (c (k + 1))
  mem : ∀ k, 1 ≤ k → k ≤ m → c k ∈ W

/-- No chords: the only adjacencies `c i ~ c j`, `i < j ≤ m + 1`, are consecutive terms and
the pair `(0, m + 1)`. -/
def Chordless (H : SimpleGraph V) (c : ℕ → V) (m : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ m + 1 → H.Adj (c i) (c j) → j = i + 1 ∨ (i = 0 ∧ j = m + 1)

/-- `c` is injective on `[0, N]`. -/
def InjUpTo (c : ℕ → V) (N : ℕ) : Prop := ∀ a ≤ N, ∀ b ≤ N, c a = c b → a = b

/-- **Existence of a walk through a connected set.** -/
theorem exists_walkThrough {W : Set V} (hW : IsConn H W) {u v : V} (hu : Attached H u W)
    (hv : Attached H v W) : ∃ m c, IsWalkThrough H W u v m c := by
  obtain ⟨w₁, hw₁, huw⟩ := hu
  obtain ⟨w₂, hw₂, hvw⟩ := hv
  have key : ∀ y, ReflTransGen (Step H W) w₁ y → ∃ (m : ℕ) (c : ℕ → V), 1 ≤ m ∧ c 0 = u ∧
      c m = y ∧ (∀ k < m, H.Adj (c k) (c (k + 1))) ∧ ∀ k, 1 ≤ k → k ≤ m → c k ∈ W := by
    intro y hy
    induction hy with
    | refl =>
      refine ⟨1, fun k => if k = 0 then u else w₁, le_rfl, by simp, by simp, ?_, ?_⟩
      · intro k hk
        obtain rfl : k = 0 := by omega
        simpa using huw
      · intro k h1 h2
        obtain rfl : k = 1 := by omega
        simpa using hw₁
    | @tail b y _ hby ih =>
      obtain ⟨m, c, hm, h0, hb, hadj, hmem⟩ := ih
      refine ⟨m + 1, fun k => if k ≤ m then c k else y, by omega, by simpa using h0,
        by simp, ?_, ?_⟩
      · intro k hk
        rcases Nat.lt_or_ge k m with hkm | hkm
        · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, ite_true]
          exact hadj k hkm
        · obtain rfl : k = m := by omega
          simp only [le_rfl, ite_true, show ¬ k + 1 ≤ k by omega, ite_false, hb]
          exact hby.1
      · intro k h1 h2
        by_cases hk : k ≤ m
        · simp only [hk, ite_true]
          exact hmem k h1 hk
        · simp only [hk, ite_false]
          exact hby.2
  obtain ⟨m, c, hm, h0, hb, hadj, hmem⟩ := key w₂ (hW w₁ hw₁ w₂ hw₂)
  refine ⟨m, fun k => if k ≤ m then c k else v, ⟨hm, by simpa using h0, by simp, ?_, ?_⟩⟩
  · intro k hk
    rcases Nat.lt_or_ge k m with hkm | hkm
    · simp only [show k ≤ m by omega, show k + 1 ≤ m by omega, ite_true]
      exact hadj k hkm
    · obtain rfl : k = m := by omega
      simp only [le_rfl, ite_true, show ¬ k + 1 ≤ k by omega, ite_false, hb]
      exact hvw.symm
  · intro k h1 h2
    simp only [h2, ite_true]
    exact hmem k h1 h2

/-- **Splice.** If `c i ~ c (i + d + 1)` with `i + d ≤ m` and `d < m`, skipping the `d` terms
in between gives a walk of length `m - d`. -/
theorem IsWalkThrough.splice {W : Set V} {u v : V} {m : ℕ} {c : ℕ → V}
    (h : IsWalkThrough H W u v m c) {i d : ℕ} (hid : i + d ≤ m) (hdm : d < m)
    (hlink : H.Adj (c i) (c (i + d + 1))) :
    IsWalkThrough H W u v (m - d) (fun k => if k ≤ i then c k else c (k + d)) := by
  refine ⟨by omega, by simpa using h.start, ?_, ?_, ?_⟩
  · simp only [show ¬ m - d + 1 ≤ i by omega, ite_false]
    rw [show m - d + 1 + d = m + 1 by omega]
    exact h.stop
  · intro k hk
    rcases Nat.lt_trichotomy k i with hki | rfl | hki
    · simp only [show k ≤ i by omega, show k + 1 ≤ i by omega, ite_true]
      exact h.adj k (by omega)
    · simp only [le_rfl, ite_true, show ¬ k + 1 ≤ k by omega, ite_false]
      rw [show k + 1 + d = k + d + 1 by omega]
      exact hlink
    · simp only [show ¬ k ≤ i by omega, show ¬ k + 1 ≤ i by omega, ite_false]
      rw [show k + 1 + d = k + d + 1 by omega]
      exact h.adj (k + d) (by omega)
  · intro k h1 h2
    by_cases hk : k ≤ i
    · simp only [hk, ite_true]
      exact h.mem k h1 (by omega)
    · simp only [hk, ite_false]
      exact h.mem (k + d) (by omega) (by omega)

/-- **Lemma SW.** A shortest walk through a connected set between two distinct vertices outside
it, both attached to it, is chordless and injective. -/
theorem exists_chordless_walkThrough {W : Set V} (hW : IsConn H W) {u v : V}
    (hu : Attached H u W) (hv : Attached H v W) (huW : u ∉ W) (hvW : v ∉ W) (huv : u ≠ v) :
    ∃ m c, IsWalkThrough H W u v m c ∧ Chordless H c m ∧ InjUpTo c (m + 1) := by
  classical
  have hex : ∃ m, ∃ c, IsWalkThrough H W u v m c := exists_walkThrough hW hu hv
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin : ∀ m', ∀ c', IsWalkThrough H W u v m' c' → m ≤ m' :=
    fun m' c' h' => Nat.find_min' hex ⟨c', h'⟩
  have hch : Chordless H c m := by
    intro i j hij hj hadj
    by_contra hcon
    have hd : m ≤ j - i - 1 := by
      by_contra hlt
      have := hmin _ _ (hc.splice (i := i) (d := j - i - 1) (by omega) (by omega)
        (by rw [show i + (j - i - 1) + 1 = j by omega]; exact hadj))
      omega
    omega
  refine ⟨m, c, hc, hch, ?_⟩
  have key : ∀ a b, a < b → b ≤ m + 1 → c a ≠ c b := by
    intro a b hab hb e
    rcases Nat.lt_or_ge b (m + 1) with hbm | hbm
    · have hadj := hc.adj b (by omega)
      rw [← e] at hadj
      rcases hch a (b + 1) (by omega) (by omega) hadj with h | ⟨rfl, h⟩
      · omega
      · obtain rfl : b = m := by omega
        exact huW (by rw [← hc.start, e]; exact hc.mem m hc.one_le le_rfl)
    · obtain rfl : b = m + 1 := by omega
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact huv (by rw [← hc.start, ← hc.stop, e])
      · have hadj := hc.adj (a - 1) (by omega)
        rw [show a - 1 + 1 = a by omega, e] at hadj
        rcases hch (a - 1) (m + 1) (by omega) le_rfl hadj with h | ⟨h, -⟩
        · omega
        · obtain rfl : a = 1 := by omega
          exact hvW (by rw [← hc.stop, ← e]; exact hc.mem 1 le_rfl hc.one_le)
  intro a ha b hb e
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd e (key a b hab hb)
  · exact hab
  · exact absurd e.symm (key b a hab ha)

end Outerplanar
