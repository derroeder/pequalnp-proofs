import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24704
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]


theorem maskOf_lt (N : Nat) (p : Nat → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [tb_maskOf]
  simp; omega

theorem getRel_lt (N : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ N) (j : Nat) : getRel l j < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[j - 1]? with
  | none => simp [Nat.two_pow_pos]
  | some x => simp only [Option.getD_some]; exact h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : Nat) (prv cur : List Nat) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact lt_of_le_of_lt Nat.and_le_left (getRel_lt _ cur hc i)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt _ cur hc i) (getRel_lt _ cur hc k)
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (getRel_lt _ cur hc i)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact getRel_lt _ prv hp i

theorem foldl_lt (n r m : Nat) (prv : List Nat) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (L : List Rule) (cur : List Nat), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur, x < 2 ^ (n ^ r) := by
  intro L
  induction L with
  | nil => intro cur hc; simpa using hc
  | cons rl L ih =>
    intro cur hc
    rw [List.foldl_cons]
    apply ih
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hc x hx
    · rw [List.mem_singleton.mp hx]; exact evalRule_lt n r m prv cur hp hc rl

theorem iter_lt (n r m : Nat) (rules : List Rule) : ∀ (k : Nat) (s : List Nat),
    (∀ x ∈ s, x < 2 ^ (n ^ r)) → ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r) := by
  intro k
  induction k with
  | zero => intro s hs; exact hs
  | succ k ih =>
    intro s hs
    exact ih _ (foldl_lt n r m s hs rules [] (by simp))

end PEqualNP.Outside.L_lib_24704

theorem PEqualNP.Outside.L_lib_24704 : (
  ∀ (n r m k i : ℕ) (rules : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) i < 2 ^ (n ^ r)
  ) := by
  intro n r m k i rules
  apply PEqualNP.Outside.L_lib_24704.getRel_lt
  apply PEqualNP.Outside.L_lib_24704.iter_lt
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.two_pow_pos _

