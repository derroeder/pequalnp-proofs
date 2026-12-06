import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30752

inductive Tr where
  | l : List ℕ → ℕ → List ℕ → ℕ → Tr
  | b : ℕ → Tr → Tr
  | c : Tr → Tr → Tr
  | e : Tr

def sg (P : List ℕ) (j : ℕ) : List (ℕ × ℕ) := P.zip (P.tail ++ [P.getD j 0])

def lk : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | p :: l, x => if p.1 = x then some p.2 else lk l x

def cands (N : List (List ℕ)) (n v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => w != v && !((N.getD v []).contains w))

def arcok (N : List (List ℕ)) (n : ℕ) (asg : List (ℕ × ℕ)) (u w : ℕ) : Bool :=
  (decide (u < n) && (N.getD u []).contains w) || asg.contains (u, w)

def closed (N : List (List ℕ)) (n : ℕ) (asg : List (ℕ × ℕ)) (A : List ℕ) (σ : List (ℕ × ℕ)) : Bool :=
  A.all (fun u => match lk σ u with
    | some w => A.contains w && arcok N n asg u w
    | none => false)

def chk (N : List (List ℕ)) (n a b k : ℕ) : Tr → Bool → List ℕ → ℕ → List (ℕ × ℕ) → Bool
  | .l A ja B jb, _, _, _, asg => A.contains a && B.contains b && A.all (fun x => !B.contains x) &&
      closed N n asg A (sg A ja) && closed N n asg B (sg B jb)
  | .b v l, _, _, _, asg => decide (v < n) && decide ((N.getD v []).length < k) &&
      chk N n a b k l true (cands N n v) v asg
  | .c t l, lm, ws, v, asg => match ws with
      | [] => false
      | w :: ws => lm && chk N n a b k t false [] 0 ((v, w) :: asg) && chk N n a b k l true ws v asg
  | .e, lm, ws, _, _ => lm && ws.isEmpty

theorem arc_sound (N M : List (List ℕ)) (n : ℕ) (asg : List (ℕ × ℕ))
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hasg : ∀ q ∈ asg, q.2 ∈ M.getD q.1 []) (u w : ℕ) (h : arcok N n asg u w = true) :
    w ∈ M.getD u [] := by
  simp only [arcok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hu, hw⟩ | hw
  · exact hN u hu w (by simpa using hw)
  · exact hasg (u, w) (by simpa using hw)

theorem closed_sound (N M : List (List ℕ)) (n : ℕ) (asg : List (ℕ × ℕ))
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hasg : ∀ q ∈ asg, q.2 ∈ M.getD q.1 []) (X : List ℕ) (σ : List (ℕ × ℕ))
    (hX : closed N n asg X σ = true) (u : ℕ) (hu : u ∈ X) :
    (lk σ u).getD 0 ∈ X ∧ (lk σ u).getD 0 ∈ M.getD u [] := by
  simp only [closed, List.all_eq_true] at hX
  have h := hX u hu
  split at h
  · rename_i w hw
    rw [hw]
    simp only [Option.getD_some]
    simp only [Bool.and_eq_true] at h
    exact ⟨by simpa using h.1, arc_sound N M n asg hN hasg u w h.2⟩
  · simp at h

theorem leaf_sound (N M : List (List ℕ)) (n a b : ℕ) (asg : List (ℕ × ℕ))
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hasg : ∀ q ∈ asg, q.2 ∈ M.getD q.1 []) (A B : List ℕ) (σ τ : List (ℕ × ℕ))
    (ha : a ∈ A) (hb : b ∈ B) (hd : ∀ x ∈ A, x ∉ B)
    (hA : closed N n asg A σ = true) (hB : closed N n asg B τ = true) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have inv : ∀ (X : List ℕ) (ρ : List (ℕ × ℕ)) (x : ℕ), closed N n asg X ρ = true → x ∈ X →
      ∀ i, (fun u => (lk ρ u).getD 0)^[i] x ∈ X := by
    intro X ρ x hX hx i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (closed_sound N M n asg hN hasg X ρ hX _ ih).1
  refine ⟨fun i => (fun u => (lk σ u).getD 0)^[i] a, fun i => (fun u => (lk τ u).getD 0)^[i] b, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(closed_sound N M n asg hN hasg A σ hA _ (inv A σ a hA ha i)).2,
      (closed_sound N M n asg hN hasg B τ hB _ (inv B τ b hB hb i)).2⟩
  · intro i j hij
    have h1 := inv A σ a hA ha i
    have h2 := inv B τ b hB hb j
    simp only at hij h1 h2
    rw [hij] at h1
    exact hd _ h1 h2

theorem chk_sound (N M : List (List ℕ)) (n a b k : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hc : ∀ u, u < n → (N.getD u []).length < k → ∃ w ∈ cands N n u, w ∈ M.getD u []) :
    ∀ (t : Tr) (lm : Bool) (ws : List ℕ) (v : ℕ) (asg : List (ℕ × ℕ)),
      (∀ q ∈ asg, q.2 ∈ M.getD q.1 []) → (lm = true → ∃ w ∈ ws, w ∈ M.getD v []) →
      chk N n a b k t lm ws v asg = true →
      ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro t
  induction t with
  | l A ja B jb =>
    intro lm ws v asg hasg _ h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, hA⟩, hB⟩ := h
    refine leaf_sound N M n a b asg hN hasg A B (sg A ja) (sg B jb) (by simpa using ha) (by simpa using hb) ?_ hA hB
    intro x hx hxB
    simp only [List.all_eq_true] at hd
    have := hd x hx
    simp [hxB] at this
  | b v' l ihl =>
    intro lm ws v asg hasg _ h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, hl⟩, hr⟩ := h
    exact ihl true (cands N n v') v' asg hasg (fun _ => hc v' hv hl) hr
  | c t l iht ihl =>
    intro lm ws v asg hasg hlm h
    cases ws with
    | nil => simp [chk] at h
    | cons w ws =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨hl, ht⟩, hr⟩ := h
      obtain ⟨w', hw'mem, hw'M⟩ := hlm hl
      rcases List.mem_cons.mp hw'mem with rfl | hmem
      · refine iht false [] 0 ((v, w') :: asg) ?_ (fun h => by simp at h) ht
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hw'M
        · exact hasg q hq
      · exact ihl true ws v asg hasg (fun _ => ⟨w', hmem, hw'M⟩) hr
  | e =>
    intro lm ws v asg hasg hlm h
    cases ws with
    | nil =>
      simp only [chk, List.isEmpty_nil, Bool.and_true] at h
      obtain ⟨w, hw, _⟩ := hlm h
      simp at hw
    | cons w ws => simp [chk] at h

theorem hc_of (N M : List (List ℕ)) (n k v : ℕ) (hl : (N.getD v []).length < k)
    (h1 : ∀ w ∈ M.getD v [], w < n ∧ w ≠ v) (h3 : k ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ cands N n v, w ∈ M.getD v [] := by
  by_contra hne
  push_neg at hne
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨hlt, hwv⟩ := h1 w hw
    by_contra hn
    exact hne w (by simp only [cands, List.mem_filter, List.mem_range, hlt, true_and]; simpa [hwv] using hn) hw
  have h4 := Finset.card_le_card hsub
  have h5 := List.toFinset_card_le (N.getD v [])
  omega

def N0 : List (List ℕ) := [[3, 4], [23, 24], [0, 31], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [0, 2, 30], [0, 2], [0, 1]]


def T0 : Tr := (.b 30 (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,1] 0) (.c (.l [21,2,0,4] 1 [23,24,25,26,27,28,29,30,3,1] 0) (.c (.l [21,2,0,3,5,7,9,11,13,15,17,19] 0 [23,24,25,26,27,28,29,30,4,6,8,10,12,14,16,18,20,22,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,5,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,6,7,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,7,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,8,9,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,9,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,10,11,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,11,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,12,13,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,13,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,14,15,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,15,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,16,17,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,17,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,18,19,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,19,1] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,20,22,1] 0) (.c (.l [21,1,24,26,27,28,29,30] 0 [23,2,0,3,4] 1) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,22,1] 0) (.c (.l [21,1,24,0,3] 1 [23,25,27,29,30] 0) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30] 1) (.c (.l [21,1,24,0,3] 1 [23,25,27,29,30] 1) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30] 3) (.c (.l [21,1,24,0,3] 1 [23,25,27,29,30] 2) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30] 5) (.c (.l [21,1,24,0,3] 1 [23,25,27,29,30] 3) (.c (.l [21,2,0,3,4] 1 [23,24,25,26,27,28,29,30,31,1] 0) .e))))))))))))))))))))))))))))))

theorem T0_ok : chk N0 32 21 23 3 T0 false [] 0 [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30752

theorem PEqualNP.Outside.L_lib_30752 : (
  let N : List (List ℕ) := [[3, 4], [23, 24], [0, 31], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 2, 22], [1, 2], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [0, 2, 30], [0, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 32 →
    (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 23 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ H
  exact PEqualNP.Outside.L_lib_30752.chk_sound PEqualNP.Outside.L_lib_30752.N0 M 32 21 23 3 (fun v hv => (H v hv).1)
    (fun u hu hl => PEqualNP.Outside.L_lib_30752.hc_of PEqualNP.Outside.L_lib_30752.N0 M 32 3 u hl (H u hu).2.1 (H u hu).2.2)
    PEqualNP.Outside.L_lib_30752.T0 false [] 0 [] (fun q hq => by simp at hq) (fun h => by simp at h) PEqualNP.Outside.L_lib_30752.T0_ok

