/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Small
import Outerplanar.Wecc.P1Cert.K6_00
import Outerplanar.Wecc.P1Cert.K6_01
import Outerplanar.Wecc.P1Cert.K6_02
import Outerplanar.Wecc.P1Cert.K6_03
import Outerplanar.Wecc.P1Cert.K6_04
import Outerplanar.Wecc.P1Cert.K6_05
import Outerplanar.Wecc.P1Cert.K6_06
import Outerplanar.Wecc.P1Cert.K6_07
import Outerplanar.Wecc.P1Cert.K6_08
import Outerplanar.Wecc.P1Cert.K6_09
import Outerplanar.Wecc.P1Cert.K6_10
import Outerplanar.Wecc.P1Cert.K6_11
import Outerplanar.Wecc.P1Cert.K6_12
import Outerplanar.Wecc.P1Cert.K6_13
import Outerplanar.Wecc.P1Cert.K6_14
import Outerplanar.Wecc.P1Cert.K6_15
import Outerplanar.Wecc.P1Cert.K6_16

/-!
# Proposition P1c, `k = 6`

The 631 certificates (the structures of `genF 6` but the loops) cover the enumeration (`cov`,
assembled from the pieces `cov…` of the certificate modules by `cov_split`), so
`ChainSI 6 0 (ρ² (1 + ε₀))` (`chainSI_6`), with `ρ² (1 + ε₀) = 1825/1152`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc.P1K6

open Outerplanar.Wecc

/-- All certificates. -/
def data : CertData :=
  d00 ++ (d01 ++ (d02 ++ (d03 ++ (d04 ++ (d05 ++ (d06 ++ (d07 ++ (d08 ++ (d09 ++ (d10 ++ (d11 ++
  (d12 ++ (d13 ++ (d14 ++ (d15 ++ (d16))))))))))))))))

theorem ok : ∀ c ∈ data, StCert 6 1825 1152 c.1 c.2.1 c.2.2 :=
  forall_mem_append_of ok00 (forall_mem_append_of ok01 (forall_mem_append_of ok02
  (forall_mem_append_of ok03 (forall_mem_append_of ok04 (forall_mem_append_of ok05
  (forall_mem_append_of ok06 (forall_mem_append_of ok07 (forall_mem_append_of ok08
  (forall_mem_append_of ok09 (forall_mem_append_of ok10 (forall_mem_append_of ok11
  (forall_mem_append_of ok12 (forall_mem_append_of ok13 (forall_mem_append_of ok14
  (forall_mem_append_of ok15 (ok16))))))))))))))))

theorem sub00 : ∀ x ∈ d00.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub01 : ∀ x ∈ d01.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub02 : ∀ x ∈ d02.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub03 : ∀ x ∈ d03.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub04 : ∀ x ∈ d04.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub05 : ∀ x ∈ d05.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub06 : ∀ x ∈ d06.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub07 : ∀ x ∈ d07.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub08 : ∀ x ∈ d08.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub09 : ∀ x ∈ d09.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub10 : ∀ x ∈ d10.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub11 : ∀ x ∈ d11.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub12 : ∀ x ∈ d12.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub13 : ∀ x ∈ d13.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub14 : ∀ x ∈ d14.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub15 : ∀ x ∈ d15.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub16 : ∀ x ∈ d16.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem node001 :
    Cov 6 ((TyL 6).drop 4) 6 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub00 cov00_00
  | 1, _ => cov_mono sub00 cov00_01
  | 2, _ => cov_mono sub00 cov00_02
  | 3, _ => cov_mono sub00 cov00_03
  | 4, _ => cov_mono sub00 cov00_04
  | 5, _ => cov_mono sub00 cov00_05
  | 6, _ => cov_mono sub00 cov00_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node002 :
    Cov 6 ((TyL 6).drop 3) 6 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node001
  | 1, _ => cov_mono sub01 cov01_00
  | 2, _ => cov_mono sub01 cov01_01
  | 3, _ => cov_mono sub01 cov01_02
  | 4, _ => cov_mono sub01 cov01_03
  | 5, _ => cov_mono sub01 cov01_04
  | 6, _ => cov_mono sub01 cov01_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node003 :
    Cov 6 ((TyL 6).drop 3) 5 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub02 cov02_00
  | 1, _ => cov_mono sub02 cov02_01
  | 2, _ => cov_mono sub02 cov02_02
  | 3, _ => cov_mono sub02 cov02_03
  | 4, _ => cov_mono sub02 cov02_04
  | 5, _ => cov_mono sub02 cov02_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node004 :
    Cov 6 ((TyL 6).drop 2) 6 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node002
  | 1, _ => node003
  | 2, _ => cov_mono sub03 cov03_00
  | 3, _ => cov_mono sub03 cov03_01
  | 4, _ => cov_mono sub03 cov03_02
  | 5, _ => cov_mono sub03 cov03_03
  | 6, _ => cov_mono sub03 cov03_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node005 :
    Cov 6 ((TyL 6).drop 3) 5 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub04 cov04_00
  | 1, _ => cov_mono sub04 cov04_01
  | 2, _ => cov_mono sub05 cov05_00
  | 3, _ => cov_mono sub05 cov05_01
  | 4, _ => cov_mono sub05 cov05_02
  | 5, _ => cov_mono sub05 cov05_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node006 :
    Cov 6 ((TyL 6).drop 2) 5 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node005
  | 1, _ => cov_mono sub05 cov05_04
  | 2, _ => cov_mono sub06 cov06_00
  | 3, _ => cov_mono sub06 cov06_01
  | 4, _ => cov_mono sub06 cov06_02
  | 5, _ => cov_mono sub06 cov06_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node007 :
    Cov 6 ((TyL 6).drop 2) 4 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub07 cov07_00
  | 1, _ => cov_mono sub08 cov08_00
  | 2, _ => cov_mono sub08 cov08_01
  | 3, _ => cov_mono sub08 cov08_02
  | 4, _ => cov_mono sub08 cov08_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node008 :
    Cov 6 ((TyL 6).drop 1) 6 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node004
  | 1, _ => node006
  | 2, _ => node007
  | 3, _ => cov_mono sub09 cov09_00
  | 4, _ => cov_mono sub09 cov09_01
  | 5, _ => cov_mono sub09 cov09_02
  | 6, _ => cov_mono sub09 cov09_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node009 :
    Cov 6 ((TyL 6).drop 3) 5 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub10 cov10_00
  | 1, _ => cov_mono sub10 cov10_01
  | 2, _ => cov_mono sub10 cov10_02
  | 3, _ => cov_mono sub10 cov10_03
  | 4, _ => cov_mono sub10 cov10_04
  | 5, _ => cov_mono sub10 cov10_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node010 :
    Cov 6 ((TyL 6).drop 2) 5 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node009
  | 1, _ => cov_mono sub11 cov11_00
  | 2, _ => cov_mono sub11 cov11_01
  | 3, _ => cov_mono sub11 cov11_02
  | 4, _ => cov_mono sub11 cov11_03
  | 5, _ => cov_mono sub11 cov11_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node011 :
    Cov 6 ((TyL 6).drop 2) 4 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub12 cov12_00
  | 1, _ => cov_mono sub12 cov12_01
  | 2, _ => cov_mono sub12 cov12_02
  | 3, _ => cov_mono sub13 cov13_00
  | 4, _ => cov_mono sub13 cov13_01
  | n + 5, h => absurd h (by simp [tySize])

theorem node012 :
    Cov 6 ((TyL 6).drop 1) 5 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node010
  | 1, _ => node011
  | 2, _ => cov_mono sub13 cov13_02
  | 3, _ => cov_mono sub13 cov13_03
  | 4, _ => cov_mono sub13 cov13_04
  | 5, _ => cov_mono sub13 cov13_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node013 :
    Cov 6 ((TyL 6).drop 2) 4 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub14 cov14_00
  | 1, _ => cov_mono sub14 cov14_01
  | 2, _ => cov_mono sub14 cov14_02
  | 3, _ => cov_mono sub14 cov14_03
  | 4, _ => cov_mono sub14 cov14_04
  | n + 5, h => absurd h (by simp [tySize])

theorem node014 :
    Cov 6 ((TyL 6).drop 1) 4 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node013
  | 1, _ => cov_mono sub15 cov15_00
  | 2, _ => cov_mono sub15 cov15_01
  | 3, _ => cov_mono sub15 cov15_02
  | 4, _ => cov_mono sub15 cov15_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node015 :
    Cov 6 ((TyL 6).drop 0) 6 ([] : SType) (data.map (·.1)) :=
  cov_split (0, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node008
  | 1, _ => node012
  | 2, _ => node014
  | 3, _ => cov_mono sub16 cov16_00
  | 4, _ => cov_mono sub16 cov16_01
  | 5, _ => cov_mono sub16 cov16_02
  | 6, _ => cov_mono sub16 cov16_03
  | n + 7, h => absurd h (by simp [tySize])

theorem cov : Cov 6 ((TyL 6).drop 0) 6 [] (data.map (·.1)) := node015

end Outerplanar.Wecc.P1K6

namespace Outerplanar.Wecc

/-- **Proposition P1c, `k = 6`.** -/
theorem chainSI_6 : ChainSI 6 0 (rho 6 ^ 2 * (1 + eps0 6)) := by
  have e : rho 6 ^ 2 * (1 + eps0 6) = ((1825 : ℕ) : ℝ) / (1152 : ℕ) := by
    norm_num [rho, eps0]
  rw [e]
  exact chainSI_of_data (by norm_num) (by norm_num) (by norm_num) P1K6.data P1K6.cov
    P1K6.ok

end Outerplanar.Wecc
