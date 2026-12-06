import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26103

def C0 : List (List ℕ) := [[0, 9, 10], [2, 5, 11], [6, 9, 10], [0, 6, 8], [0, 6, 11], [2, 5, 8], [2, 4, 6], [0, 2, 4]]

def masks : List ℕ := [28, 3, 21, 6, 9, 5, 1, 7]

def occ : List (List (ℕ × ℕ)) := [[(0, 0), (3, 0), (4, 0), (7, 0)], [(1, 0), (5, 0), (6, 0), (7, 1)], [(1, 1), (5, 1), (6, 1), (7, 2)], [(2, 0), (3, 1), (4, 1), (6, 2)], [(0, 1), (2, 1), (3, 2), (5, 2)], [(0, 2), (1, 2), (2, 2), (4, 2)]]

def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBits k).flatMap (fun l => [false :: l, true :: l])

theorem mem_allBits : ∀ l : List Bool, l ∈ allBits l.length
  | [] => by simp [allBits]
  | b :: l => by
    simp only [List.length_cons, allBits, List.mem_flatMap]
    exact ⟨l, mem_allBits l, by cases b <;> simp⟩

def tab : List (List (List Bool × ℕ)) := [[([true, false, false, false], 35), ([false, true, false, false], 57), ([true, true, false, false], 57), ([false, false, true, false], 9), ([true, false, true, false], 9), ([false, true, true, false], 9), ([true, true, true, false], 9), ([false, false, false, true], 7), ([true, false, false, true], 7), ([false, true, false, true], 55), ([true, true, false, true], 55), ([false, false, true, true], 7), ([true, false, true, true], 7), ([false, true, true, true], 29)], [([true, false, false, false], 3), ([false, true, false, false], 51), ([true, true, false, false], 3), ([false, false, true, false], 14), ([true, false, true, false], 10), ([false, true, true, false], 58), ([true, true, true, false], 10), ([false, false, false, true], 7), ([true, false, false, true], 3), ([false, true, false, true], 51), ([true, true, false, true], 3), ([false, false, true, true], 7), ([true, false, true, true], 7), ([false, true, true, true], 55)], [([true, false, false, false], 53), ([false, true, false, false], 5), ([true, true, false, false], 5), ([false, false, true, false], 14), ([true, false, true, false], 60), ([false, true, true, false], 12), ([true, true, true, false], 12), ([false, false, false, true], 7), ([true, false, false, true], 53), ([false, true, false, true], 5), ([true, true, false, true], 5), ([false, false, true, true], 7), ([true, false, true, true], 55), ([false, true, true, true], 7)], [([true, false, false, false], 42), ([false, true, false, false], 57), ([true, true, false, false], 57), ([false, false, true, false], 9), ([true, false, true, false], 9), ([false, true, true, false], 9), ([true, true, true, false], 9), ([false, false, false, true], 14), ([true, false, false, true], 14), ([false, true, false, true], 62), ([true, true, false, true], 62), ([false, false, true, true], 14), ([true, false, true, true], 14), ([false, true, true, true], 29)], [([true, false, false, false], 28), ([false, true, false, false], 21), ([true, true, false, false], 20), ([false, false, true, false], 57), ([true, false, true, false], 28), ([false, true, true, false], 21), ([true, true, true, false], 21), ([false, false, false, true], 51), ([true, false, false, true], 58), ([false, true, false, true], 51), ([true, true, false, true], 22), ([false, false, true, true], 51), ([true, false, true, true], 58), ([false, true, true, true], 51)], [([true, false, false, false], 35), ([false, true, false, false], 53), ([true, true, false, false], 53), ([false, false, true, false], 42), ([true, false, true, false], 35), ([false, true, true, false], 60), ([true, true, true, false], 41), ([false, false, false, true], 54), ([true, false, false, true], 35), ([false, true, false, true], 52), ([true, true, false, true], 53), ([false, false, true, true], 42), ([true, false, true, true], 35), ([false, true, true, true], 60)]]

def bm (v : ℕ) (bits : List Bool) : ℕ := ((tab.getD v []).lookup bits).getD 0

def rep (v : ℕ) (bits : List Bool) (c p : ℕ) : Bool :=
  ((occ.getD v []).zip bits).any (fun x => x.2 && decide (x.1 = (c, p)))

def val (v : ℕ) (bits : List Bool) (c p : ℕ) : Bool :=
  (if rep v bits c p then (bm v bits).testBit 6 else (bm v bits).testBit ((C0.getD c []).getD p 0 / 2)) !=
    ((C0.getD c []).getD p 0 % 2 == 1)

theorem rep_map (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool) (cp : ℕ × ℕ) :
    (l.zip (l.map f)).any (fun x => x.2 && decide (x.1 = cp)) = true ↔ cp ∈ l ∧ f cp = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, h1⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · exact Or.inl ⟨h2, rfl⟩
      · exact Or.inr ⟨h1, h2⟩

theorem getD_map_lt (l : List ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p < l.length) :
    (l.map f).getD p 0 = f (l.getD p 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]

theorem occ_any : ∀ c, c < 8 → ∀ p, p < (C0.getD c []).length →
    (occ.getD ((C0.getD c []).getD p 0 / 2) []).any (fun x => decide (x = (c, p))) = true := by
  decide +kernel

theorem mem_of_any (l : List (ℕ × ℕ)) (cp : ℕ × ℕ) (h : l.any (fun x => decide (x = cp)) = true) : cp ∈ l := by
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, e⟩ := h
  rw [decide_eq_true_eq] at e
  exact e ▸ hx

theorem occ_ok (c : ℕ) (hc : c < 8) (p : ℕ) (hp : p < (C0.getD c []).length) :
    (c, p) ∈ occ.getD ((C0.getD c []).getD p 0 / 2) [] :=
  mem_of_any _ _ (occ_any c hc p hp)

theorem var_lt : ∀ c, c < 8 → ∀ p, p < (C0.getD c []).length → (C0.getD c []).getD p 0 / 2 < 6 := by
  decide +kernel

theorem table_ok : ∀ v, v < 6 → ∀ bits, bits ∈ allBits (occ.getD v []).length → bits.any id = true →
    bits.any (fun b => !b) = true → ∀ c, c < 8 → ∃ p, p < (C0.getD c []).length ∧ ∃ q, q < (C0.getD c []).length ∧
      val v bits c p ≠ val v bits c q := by
  decide +kernel

theorem bad0 : ∀ a0 a1 a2 a3 a4 a5 : Bool, ¬ ∀ c, c < 8 → ∃ p, p < (C0.getD c []).length ∧ ∃ q, q < (C0.getD c []).length ∧
    (([a0, a1, a2, a3, a4, a5].getD ((C0.getD c []).getD p 0 / 2) false) != ((C0.getD c []).getD p 0 % 2 == 1)) ≠
    (([a0, a1, a2, a3, a4, a5].getD ((C0.getD c []).getD q 0 / 2) false) != ((C0.getD c []).getD q 0 % 2 == 1)) := by
  decide +kernel

end PEqualNP.Outside.L_lib_26103

theorem PEqualNP.Outside.L_lib_26103 : (
  ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
      Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
    n ≤ 6 →
    (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
       (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
          (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
    (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
    bad Cl → minl Cl → Cl.length = n + 2 →
    ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp)
  ) := by
  intro h
  have h1 := h PEqualNP.Outside.L_lib_26103.C0 6
  dsimp only at h1
  refine absurd (h1 (by decide) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide)) ?_
  · rintro ⟨A, hA⟩
    apply PEqualNP.Outside.L_lib_26103.bad0 (A 0) (A 1) (A 2) (A 3) (A 4) (A 5)
    intro c hc
    obtain ⟨p, hp, q, hq, hne⟩ := hA c hc
    refine ⟨p, hp, q, hq, ?_⟩
    have e : ∀ x, x < 6 → [A 0, A 1, A 2, A 3, A 4, A 5].getD x false = A x := by
      intro x hx
      interval_cases x <;> rfl
    rw [e _ (PEqualNP.Outside.L_lib_26103.var_lt c hc p hp), e _ (PEqualNP.Outside.L_lib_26103.var_lt c hc q hq)]
    exact hne
  · intro c hc
    refine ⟨fun v => (PEqualNP.Outside.L_lib_26103.masks.getD c 0).testBit v, ?_⟩
    revert c
    decide +kernel
  · rintro ⟨Cp, g, ⟨hlen, hmap⟩, ⟨hsq1, hsq2⟩, hbad⟩
    have hl : Cp.length = 8 := by rw [hlen]; rfl
    have hlenc : ∀ c, c < 8 → (Cp.getD c []).length = (PEqualNP.Outside.L_lib_26103.C0.getD c []).length := by
      intro c hc
      rw [← hmap c (by omega), List.length_map]
    have hg : ∀ c, c < 8 → ∀ p, p < (Cp.getD c []).length →
        g ((Cp.getD c []).getD p 0 / 2) = (PEqualNP.Outside.L_lib_26103.C0.getD c []).getD p 0 / 2 ∧
        (Cp.getD c []).getD p 0 % 2 = (PEqualNP.Outside.L_lib_26103.C0.getD c []).getD p 0 % 2 := by
      intro c hc p hp
      have e := PEqualNP.Outside.L_lib_26103.getD_map_lt (Cp.getD c []) (fun l => 2 * g (l / 2) + l % 2) p hp
      rw [hmap c (by omega)] at e
      rw [e]
      omega
    have hgv : ∀ u, u < 8 → g u < 6 := by
      intro u hu
      obtain ⟨c, hc, p, hp, hv⟩ := hsq2 u (by omega)
      rw [hl] at hc
      have e := (hg c hc p hp).1
      rw [hv] at e
      rw [e]
      exact PEqualNP.Outside.L_lib_26103.var_lt c hc p (by rw [← hlenc c hc]; exact hp)
    obtain ⟨u1, hu1, u2, hu2, hne, hgeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range 8) (t := Finset.range 6) (f := g) (by simp) (by
        intro u hu
        simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range] at hu ⊢
        exact hgv u hu)
    simp only [Finset.mem_range] at hu1 hu2
    set bits : List Bool := (PEqualNP.Outside.L_lib_26103.occ.getD (g u1) []).map
      (fun cp => decide ((Cp.getD cp.1 []).getD cp.2 0 / 2 = u1)) with hbits
    have hany1 : bits.any id = true := by
      obtain ⟨c, hc, p, hp, hv⟩ := hsq2 u1 (by omega)
      rw [hl] at hc
      have hm := PEqualNP.Outside.L_lib_26103.occ_ok c hc p (by rw [← hlenc c hc]; exact hp)
      rw [← (hg c hc p hp).1, hv] at hm
      rw [List.any_eq_true]
      exact ⟨_, List.mem_map.mpr ⟨(c, p), hm, rfl⟩, decide_eq_true hv⟩
    have hany2 : bits.any (fun b => !b) = true := by
      obtain ⟨c, hc, p, hp, hv⟩ := hsq2 u2 (by omega)
      rw [hl] at hc
      have hm := PEqualNP.Outside.L_lib_26103.occ_ok c hc p (by rw [← hlenc c hc]; exact hp)
      rw [← (hg c hc p hp).1, hv, ← hgeq] at hm
      rw [List.any_eq_true]
      exact ⟨_, List.mem_map.mpr ⟨(c, p), hm, rfl⟩, by
        show (!decide ((Cp.getD c []).getD p 0 / 2 = u1)) = true
        rw [hv, decide_eq_false (Ne.symm hne)]
        rfl⟩
    have hmem : bits ∈ PEqualNP.Outside.L_lib_26103.allBits (PEqualNP.Outside.L_lib_26103.occ.getD (g u1) []).length := by
      have e := PEqualNP.Outside.L_lib_26103.mem_allBits bits
      rw [show bits.length = (PEqualNP.Outside.L_lib_26103.occ.getD (g u1) []).length by simp [hbits]] at e
      exact e
    have hval : ∀ c, c < 8 → ∀ p, p < (Cp.getD c []).length →
        ((if (Cp.getD c []).getD p 0 / 2 = u1 then (PEqualNP.Outside.L_lib_26103.bm (g u1) bits).testBit 6
          else (PEqualNP.Outside.L_lib_26103.bm (g u1) bits).testBit (g ((Cp.getD c []).getD p 0 / 2))) !=
          ((Cp.getD c []).getD p 0 % 2 == 1)) = PEqualNP.Outside.L_lib_26103.val (g u1) bits c p := by
      intro c hc p hp
      obtain ⟨hg1, hs⟩ := hg c hc p hp
      have hp0 : p < (PEqualNP.Outside.L_lib_26103.C0.getD c []).length := by rw [← hlenc c hc]; exact hp
      unfold PEqualNP.Outside.L_lib_26103.val
      rw [hs]
      by_cases hu : (Cp.getD c []).getD p 0 / 2 = u1
      · have hrep : PEqualNP.Outside.L_lib_26103.rep (g u1) bits c p = true := by
          unfold PEqualNP.Outside.L_lib_26103.rep
          rw [hbits, PEqualNP.Outside.L_lib_26103.rep_map]
          refine ⟨?_, decide_eq_true hu⟩
          have e := PEqualNP.Outside.L_lib_26103.occ_ok c hc p hp0
          rw [← hg1, hu] at e
          exact e
        rw [if_pos hu, hrep, if_pos rfl]
      · have hrep : PEqualNP.Outside.L_lib_26103.rep (g u1) bits c p = false := by
          rw [Bool.eq_false_iff]
          intro e
          unfold PEqualNP.Outside.L_lib_26103.rep at e
          rw [hbits, PEqualNP.Outside.L_lib_26103.rep_map] at e
          exact hu (by simpa using e.2)
        rw [if_neg hu, hrep, hg1]
        rfl
    apply hbad
    refine ⟨fun u => if u = u1 then (PEqualNP.Outside.L_lib_26103.bm (g u1) bits).testBit 6 else (PEqualNP.Outside.L_lib_26103.bm (g u1) bits).testBit (g u), ?_⟩
    intro c hc
    rw [hl] at hc
    obtain ⟨p, hp, q, hq, hne'⟩ := PEqualNP.Outside.L_lib_26103.table_ok (g u1) (hgv u1 hu1) bits hmem hany1 hany2 c hc
    have hp' : p < (Cp.getD c []).length := by rw [hlenc c hc]; exact hp
    have hq' : q < (Cp.getD c []).length := by rw [hlenc c hc]; exact hq
    refine ⟨p, hp', q, hq', ?_⟩
    simp only []
    rw [hval c hc p hp', hval c hc q hq']
    exact hne'

