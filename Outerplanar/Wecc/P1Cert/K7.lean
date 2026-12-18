/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Small
import Outerplanar.Wecc.P1Cert.K7_00
import Outerplanar.Wecc.P1Cert.K7_01
import Outerplanar.Wecc.P1Cert.K7_02
import Outerplanar.Wecc.P1Cert.K7_03
import Outerplanar.Wecc.P1Cert.K7_04
import Outerplanar.Wecc.P1Cert.K7_05
import Outerplanar.Wecc.P1Cert.K7_06
import Outerplanar.Wecc.P1Cert.K7_07
import Outerplanar.Wecc.P1Cert.K7_08
import Outerplanar.Wecc.P1Cert.K7_09
import Outerplanar.Wecc.P1Cert.K7_10
import Outerplanar.Wecc.P1Cert.K7_11
import Outerplanar.Wecc.P1Cert.K7_12
import Outerplanar.Wecc.P1Cert.K7_13
import Outerplanar.Wecc.P1Cert.K7_14
import Outerplanar.Wecc.P1Cert.K7_15
import Outerplanar.Wecc.P1Cert.K7_16
import Outerplanar.Wecc.P1Cert.K7_17
import Outerplanar.Wecc.P1Cert.K7_18
import Outerplanar.Wecc.P1Cert.K7_19
import Outerplanar.Wecc.P1Cert.K7_20
import Outerplanar.Wecc.P1Cert.K7_21
import Outerplanar.Wecc.P1Cert.K7_22
import Outerplanar.Wecc.P1Cert.K7_23
import Outerplanar.Wecc.P1Cert.K7_24
import Outerplanar.Wecc.P1Cert.K7_25
import Outerplanar.Wecc.P1Cert.K7_26
import Outerplanar.Wecc.P1Cert.K7_27
import Outerplanar.Wecc.P1Cert.K7_28
import Outerplanar.Wecc.P1Cert.K7_29
import Outerplanar.Wecc.P1Cert.K7_30
import Outerplanar.Wecc.P1Cert.K7_31
import Outerplanar.Wecc.P1Cert.K7_32
import Outerplanar.Wecc.P1Cert.K7_33
import Outerplanar.Wecc.P1Cert.K7_34
import Outerplanar.Wecc.P1Cert.K7_35
import Outerplanar.Wecc.P1Cert.K7_36
import Outerplanar.Wecc.P1Cert.K7_37

/-!
# Proposition P1c, `k = 7`

The 1398 certificates (the structures of `genF 7` but the loops) cover the enumeration (`cov`,
assembled from the pieces `cov…` of the certificate modules by `cov_split`), so
`ChainSI 7 0 (ρ² (1 + ε₀))` (`chainSI_7`), with `ρ² (1 + ε₀) = 1269/875`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc.P1K7

open Outerplanar.Wecc

/-- All certificates. -/
def data : CertData :=
  d00 ++ (d01 ++ (d02 ++ (d03 ++ (d04 ++ (d05 ++ (d06 ++ (d07 ++ (d08 ++ (d09 ++ (d10 ++ (d11 ++
  (d12 ++ (d13 ++ (d14 ++ (d15 ++ (d16 ++ (d17 ++ (d18 ++ (d19 ++ (d20 ++ (d21 ++ (d22 ++ (d23 ++
  (d24 ++ (d25 ++ (d26 ++ (d27 ++ (d28 ++ (d29 ++ (d30 ++ (d31 ++ (d32 ++ (d33 ++ (d34 ++ (d35 ++
  (d36 ++ (d37)))))))))))))))))))))))))))))))))))))

theorem ok : ∀ c ∈ data, StCert 7 1269 875 c.1 c.2.1 c.2.2 :=
  forall_mem_append_of ok00 (forall_mem_append_of ok01 (forall_mem_append_of ok02
  (forall_mem_append_of ok03 (forall_mem_append_of ok04 (forall_mem_append_of ok05
  (forall_mem_append_of ok06 (forall_mem_append_of ok07 (forall_mem_append_of ok08
  (forall_mem_append_of ok09 (forall_mem_append_of ok10 (forall_mem_append_of ok11
  (forall_mem_append_of ok12 (forall_mem_append_of ok13 (forall_mem_append_of ok14
  (forall_mem_append_of ok15 (forall_mem_append_of ok16 (forall_mem_append_of ok17
  (forall_mem_append_of ok18 (forall_mem_append_of ok19 (forall_mem_append_of ok20
  (forall_mem_append_of ok21 (forall_mem_append_of ok22 (forall_mem_append_of ok23
  (forall_mem_append_of ok24 (forall_mem_append_of ok25 (forall_mem_append_of ok26
  (forall_mem_append_of ok27 (forall_mem_append_of ok28 (forall_mem_append_of ok29
  (forall_mem_append_of ok30 (forall_mem_append_of ok31 (forall_mem_append_of ok32
  (forall_mem_append_of ok33 (forall_mem_append_of ok34 (forall_mem_append_of ok35
  (forall_mem_append_of ok36 (ok37)))))))))))))))))))))))))))))))))))))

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

theorem sub17 : ∀ x ∈ d17.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub18 : ∀ x ∈ d18.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub19 : ∀ x ∈ d19.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub20 : ∀ x ∈ d20.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub21 : ∀ x ∈ d21.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub22 : ∀ x ∈ d22.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub23 : ∀ x ∈ d23.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub24 : ∀ x ∈ d24.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub25 : ∀ x ∈ d25.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub26 : ∀ x ∈ d26.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub27 : ∀ x ∈ d27.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub28 : ∀ x ∈ d28.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub29 : ∀ x ∈ d29.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub30 : ∀ x ∈ d30.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub31 : ∀ x ∈ d31.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub32 : ∀ x ∈ d32.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub33 : ∀ x ∈ d33.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub34 : ∀ x ∈ d34.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub35 : ∀ x ∈ d35.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub36 : ∀ x ∈ d36.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub37 : ∀ x ∈ d37.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem node001 :
    Cov 7 ((TyL 7).drop 5) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub00 cov00_00
  | 1, _ => cov_mono sub00 cov00_01
  | 2, _ => cov_mono sub01 cov01_00
  | 3, _ => cov_mono sub01 cov01_01
  | n + 4, h => absurd h (by simp [tySize])

theorem node002 :
    Cov 7 ((TyL 7).drop 4) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node001
  | 1, _ => cov_mono sub01 cov01_02
  | 2, _ => cov_mono sub01 cov01_03
  | 3, _ => cov_mono sub01 cov01_04
  | 4, _ => cov_mono sub01 cov01_05
  | 5, _ => cov_mono sub01 cov01_06
  | 6, _ => cov_mono sub01 cov01_07
  | 7, _ => cov_mono sub01 cov01_08
  | n + 8, h => absurd h (by simp [tySize])

theorem node003 :
    Cov 7 ((TyL 7).drop 4) 6 [((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub02 cov02_00
  | 1, _ => cov_mono sub02 cov02_01
  | 2, _ => cov_mono sub02 cov02_02
  | 3, _ => cov_mono sub02 cov02_03
  | 4, _ => cov_mono sub02 cov02_04
  | 5, _ => cov_mono sub02 cov02_05
  | 6, _ => cov_mono sub02 cov02_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node004 :
    Cov 7 ((TyL 7).drop 3) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node002
  | 1, _ => node003
  | 2, _ => cov_mono sub03 cov03_00
  | 3, _ => cov_mono sub03 cov03_01
  | 4, _ => cov_mono sub03 cov03_02
  | 5, _ => cov_mono sub03 cov03_03
  | 6, _ => cov_mono sub03 cov03_04
  | 7, _ => cov_mono sub03 cov03_05
  | n + 8, h => absurd h (by simp [tySize])

theorem node005 :
    Cov 7 ((TyL 7).drop 4) 6 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub04 cov04_00
  | 1, _ => cov_mono sub04 cov04_01
  | 2, _ => cov_mono sub04 cov04_02
  | 3, _ => cov_mono sub04 cov04_03
  | 4, _ => cov_mono sub04 cov04_04
  | 5, _ => cov_mono sub04 cov04_05
  | 6, _ => cov_mono sub04 cov04_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node006 :
    Cov 7 ((TyL 7).drop 3) 6 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node005
  | 1, _ => cov_mono sub05 cov05_00
  | 2, _ => cov_mono sub05 cov05_01
  | 3, _ => cov_mono sub05 cov05_02
  | 4, _ => cov_mono sub05 cov05_03
  | 5, _ => cov_mono sub05 cov05_04
  | 6, _ => cov_mono sub05 cov05_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node007 :
    Cov 7 ((TyL 7).drop 3) 5 [((1, false, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub06 cov06_00
  | 1, _ => cov_mono sub06 cov06_01
  | 2, _ => cov_mono sub06 cov06_02
  | 3, _ => cov_mono sub06 cov06_03
  | 4, _ => cov_mono sub06 cov06_04
  | 5, _ => cov_mono sub06 cov06_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node008 :
    Cov 7 ((TyL 7).drop 2) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node004
  | 1, _ => node006
  | 2, _ => node007
  | 3, _ => cov_mono sub07 cov07_00
  | 4, _ => cov_mono sub07 cov07_01
  | 5, _ => cov_mono sub07 cov07_02
  | 6, _ => cov_mono sub07 cov07_03
  | 7, _ => cov_mono sub07 cov07_04
  | n + 8, h => absurd h (by simp [tySize])

theorem node009 :
    Cov 7 ((TyL 7).drop 4) 6 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub08 cov08_00
  | 1, _ => cov_mono sub09 cov09_00
  | 2, _ => cov_mono sub09 cov09_01
  | 3, _ => cov_mono sub09 cov09_02
  | 4, _ => cov_mono sub09 cov09_03
  | 5, _ => cov_mono sub09 cov09_04
  | 6, _ => cov_mono sub09 cov09_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node010 :
    Cov 7 ((TyL 7).drop 3) 6 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node009
  | 1, _ => cov_mono sub09 cov09_06
  | 2, _ => cov_mono sub10 cov10_00
  | 3, _ => cov_mono sub10 cov10_01
  | 4, _ => cov_mono sub10 cov10_02
  | 5, _ => cov_mono sub10 cov10_03
  | 6, _ => cov_mono sub10 cov10_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node011 :
    Cov 7 ((TyL 7).drop 3) 5 [((1, false, false), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub11 cov11_00
  | 1, _ => cov_mono sub11 cov11_01
  | 2, _ => cov_mono sub12 cov12_00
  | 3, _ => cov_mono sub12 cov12_01
  | 4, _ => cov_mono sub12 cov12_02
  | 5, _ => cov_mono sub12 cov12_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node012 :
    Cov 7 ((TyL 7).drop 2) 6 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node010
  | 1, _ => node011
  | 2, _ => cov_mono sub12 cov12_04
  | 3, _ => cov_mono sub13 cov13_00
  | 4, _ => cov_mono sub13 cov13_01
  | 5, _ => cov_mono sub13 cov13_02
  | 6, _ => cov_mono sub13 cov13_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node013 :
    Cov 7 ((TyL 7).drop 3) 5 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub14 cov14_00
  | 1, _ => cov_mono sub15 cov15_00
  | 2, _ => cov_mono sub15 cov15_01
  | 3, _ => cov_mono sub15 cov15_02
  | 4, _ => cov_mono sub15 cov15_03
  | 5, _ => cov_mono sub15 cov15_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node014 :
    Cov 7 ((TyL 7).drop 2) 5 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node013
  | 1, _ => cov_mono sub16 cov16_00
  | 2, _ => cov_mono sub17 cov17_00
  | 3, _ => cov_mono sub17 cov17_01
  | 4, _ => cov_mono sub17 cov17_02
  | 5, _ => cov_mono sub17 cov17_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node015 :
    Cov 7 ((TyL 7).drop 2) 4 [((1, false, false), 3)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub18 cov18_00
  | 1, _ => cov_mono sub19 cov19_00
  | 2, _ => cov_mono sub19 cov19_01
  | 3, _ => cov_mono sub19 cov19_02
  | 4, _ => cov_mono sub19 cov19_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node016 :
    Cov 7 ((TyL 7).drop 1) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node008
  | 1, _ => node012
  | 2, _ => node014
  | 3, _ => node015
  | 4, _ => cov_mono sub20 cov20_00
  | 5, _ => cov_mono sub20 cov20_01
  | 6, _ => cov_mono sub20 cov20_02
  | 7, _ => cov_mono sub20 cov20_03
  | n + 8, h => absurd h (by simp [tySize])

theorem node017 :
    Cov 7 ((TyL 7).drop 4) 6 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub21 cov21_00
  | 1, _ => cov_mono sub21 cov21_01
  | 2, _ => cov_mono sub21 cov21_02
  | 3, _ => cov_mono sub21 cov21_03
  | 4, _ => cov_mono sub21 cov21_04
  | 5, _ => cov_mono sub21 cov21_05
  | 6, _ => cov_mono sub21 cov21_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node018 :
    Cov 7 ((TyL 7).drop 3) 6 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node017
  | 1, _ => cov_mono sub22 cov22_00
  | 2, _ => cov_mono sub22 cov22_01
  | 3, _ => cov_mono sub22 cov22_02
  | 4, _ => cov_mono sub22 cov22_03
  | 5, _ => cov_mono sub22 cov22_04
  | 6, _ => cov_mono sub22 cov22_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node019 :
    Cov 7 ((TyL 7).drop 3) 5 [((0, true, true), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub23 cov23_00
  | 1, _ => cov_mono sub23 cov23_01
  | 2, _ => cov_mono sub23 cov23_02
  | 3, _ => cov_mono sub23 cov23_03
  | 4, _ => cov_mono sub23 cov23_04
  | 5, _ => cov_mono sub23 cov23_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node020 :
    Cov 7 ((TyL 7).drop 2) 6 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node018
  | 1, _ => node019
  | 2, _ => cov_mono sub24 cov24_00
  | 3, _ => cov_mono sub24 cov24_01
  | 4, _ => cov_mono sub24 cov24_02
  | 5, _ => cov_mono sub24 cov24_03
  | 6, _ => cov_mono sub24 cov24_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node021 :
    Cov 7 ((TyL 7).drop 3) 5 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub25 cov25_00
  | 1, _ => cov_mono sub25 cov25_01
  | 2, _ => cov_mono sub26 cov26_00
  | 3, _ => cov_mono sub26 cov26_01
  | 4, _ => cov_mono sub26 cov26_02
  | 5, _ => cov_mono sub26 cov26_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node022 :
    Cov 7 ((TyL 7).drop 2) 5 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node021
  | 1, _ => cov_mono sub26 cov26_04
  | 2, _ => cov_mono sub27 cov27_00
  | 3, _ => cov_mono sub27 cov27_01
  | 4, _ => cov_mono sub27 cov27_02
  | 5, _ => cov_mono sub27 cov27_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node023 :
    Cov 7 ((TyL 7).drop 2) 4 [((0, true, true), 1), ((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub28 cov28_00
  | 1, _ => cov_mono sub29 cov29_00
  | 2, _ => cov_mono sub29 cov29_01
  | 3, _ => cov_mono sub29 cov29_02
  | 4, _ => cov_mono sub29 cov29_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node024 :
    Cov 7 ((TyL 7).drop 1) 6 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node020
  | 1, _ => node022
  | 2, _ => node023
  | 3, _ => cov_mono sub30 cov30_00
  | 4, _ => cov_mono sub30 cov30_01
  | 5, _ => cov_mono sub30 cov30_02
  | 6, _ => cov_mono sub30 cov30_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node025 :
    Cov 7 ((TyL 7).drop 3) 5 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub31 cov31_00
  | 1, _ => cov_mono sub31 cov31_01
  | 2, _ => cov_mono sub31 cov31_02
  | 3, _ => cov_mono sub31 cov31_03
  | 4, _ => cov_mono sub31 cov31_04
  | 5, _ => cov_mono sub31 cov31_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node026 :
    Cov 7 ((TyL 7).drop 2) 5 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node025
  | 1, _ => cov_mono sub32 cov32_00
  | 2, _ => cov_mono sub32 cov32_01
  | 3, _ => cov_mono sub32 cov32_02
  | 4, _ => cov_mono sub32 cov32_03
  | 5, _ => cov_mono sub32 cov32_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node027 :
    Cov 7 ((TyL 7).drop 2) 4 [((0, true, true), 2), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub33 cov33_00
  | 1, _ => cov_mono sub33 cov33_01
  | 2, _ => cov_mono sub33 cov33_02
  | 3, _ => cov_mono sub34 cov34_00
  | 4, _ => cov_mono sub34 cov34_01
  | n + 5, h => absurd h (by simp [tySize])

theorem node028 :
    Cov 7 ((TyL 7).drop 1) 5 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node026
  | 1, _ => node027
  | 2, _ => cov_mono sub34 cov34_02
  | 3, _ => cov_mono sub34 cov34_03
  | 4, _ => cov_mono sub34 cov34_04
  | 5, _ => cov_mono sub34 cov34_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node029 :
    Cov 7 ((TyL 7).drop 2) 4 [((0, true, true), 3)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub35 cov35_00
  | 1, _ => cov_mono sub35 cov35_01
  | 2, _ => cov_mono sub35 cov35_02
  | 3, _ => cov_mono sub35 cov35_03
  | 4, _ => cov_mono sub35 cov35_04
  | n + 5, h => absurd h (by simp [tySize])

theorem node030 :
    Cov 7 ((TyL 7).drop 1) 4 [((0, true, true), 3)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node029
  | 1, _ => cov_mono sub36 cov36_00
  | 2, _ => cov_mono sub36 cov36_01
  | 3, _ => cov_mono sub36 cov36_02
  | 4, _ => cov_mono sub36 cov36_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node031 :
    Cov 7 ((TyL 7).drop 0) 7 ([] : SType) (data.map (·.1)) :=
  cov_split (0, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node016
  | 1, _ => node024
  | 2, _ => node028
  | 3, _ => node030
  | 4, _ => cov_mono sub37 cov37_00
  | 5, _ => cov_mono sub37 cov37_01
  | 6, _ => cov_mono sub37 cov37_02
  | 7, _ => cov_mono sub37 cov37_03
  | n + 8, h => absurd h (by simp [tySize])

theorem cov : Cov 7 ((TyL 7).drop 0) 7 [] (data.map (·.1)) := node031

end Outerplanar.Wecc.P1K7

namespace Outerplanar.Wecc

/-- **Proposition P1c, `k = 7`.** -/
theorem chainSI_7 : ChainSI 7 0 (rho 7 ^ 2 * (1 + eps0 7)) := by
  have e : rho 7 ^ 2 * (1 + eps0 7) = ((1269 : ℕ) : ℝ) / (875 : ℕ) := by
    norm_num [rho, eps0]
  rw [e]
  exact chainSI_of_data (by norm_num) (by norm_num) (by norm_num) P1K7.data P1K7.cov
    P1K7.ok

end Outerplanar.Wecc
