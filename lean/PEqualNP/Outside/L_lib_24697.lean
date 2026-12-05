import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24697
open PEqualNP.UniformTemplate

theorem foldl_prefix (n r m : Nat) (prv : List Nat) : ∀ (L : List Rule) (cur : List Nat),
    ∃ tl, L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ tl := by
  intro L
  induction L with
  | nil => intro cur; exact ⟨[], by simp⟩
  | cons rl L ih =>
    intro cur
    obtain ⟨tl, h⟩ := ih (cur ++ [evalRule n r m prv cur rl])
    exact ⟨[evalRule n r m prv cur rl] ++ tl, by rw [List.foldl_cons, h, List.append_assoc]⟩

theorem foldl_length (n r m : Nat) (prv : List Nat) : ∀ (L : List Rule) (cur : List Nat),
    (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length = cur.length + L.length := by
  intro L
  induction L with
  | nil => intro cur; simp
  | cons rl L ih => intro cur; rw [List.foldl_cons, ih]; simp; omega

theorem round_len (n r m : Nat) (A : List Rule) (prv : List Nat) :
    (PEqualNP.UniformTemplate.round n r m A prv).length = A.length := by
  unfold PEqualNP.UniformTemplate.round
  rw [foldl_length]; simp

end PEqualNP.Outside.L_lib_24697

theorem PEqualNP.Outside.L_lib_24697 : (
  ∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (i : ℕ),
    1 ≤ i → i ≤ A.length →
    let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) prv;
    ∀ t : ℕ, t < n ^ r →
      Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t = !(Nat.testBit (PEqualNP.UniformTemplate.getRel s i) t)
  ) := by
  intro n r m A B prv i hi hiA s t ht
  have hs : s = (B.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl])
      (PEqualNP.UniformTemplate.round n r m A prv ++
        [PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv)
          (PEqualNP.UniformTemplate.Rule.not i)])) := by
    show PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.not i :: B)) prv = _
    unfold PEqualNP.UniformTemplate.round
    rw [List.foldl_append, List.foldl_cons]
  obtain ⟨tl, htl⟩ := PEqualNP.Outside.L_lib_24697.foldl_prefix n r m prv B
    (PEqualNP.UniformTemplate.round n r m A prv ++
      [PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv)
        (PEqualNP.UniformTemplate.Rule.not i)])
  rw [htl] at hs
  have hlen := PEqualNP.Outside.L_lib_24697.round_len n r m A prv
  have e1 : PEqualNP.UniformTemplate.getRel s (A.length + 1) =
      (2 ^ (n ^ r) - 1) ^^^ PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
    rw [hs]
    unfold PEqualNP.UniformTemplate.getRel
    rw [Nat.add_sub_cancel, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    rw [hlen, Nat.sub_self]
    simp [PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel]
  have e2 : PEqualNP.UniformTemplate.getRel s i =
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
    rw [hs]
    unfold PEqualNP.UniformTemplate.getRel
    rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  rw [e1, e2, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [ht]

