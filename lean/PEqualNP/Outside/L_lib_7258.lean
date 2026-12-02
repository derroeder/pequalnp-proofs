import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7258_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [1, 6, 12, 15, 21, 24, 27, 32, 35, 37, 41, 46, 52, 55, 58]

def Z : List Nat := [0, 2, 4, 3, 5, 8, 3, 33, 3, 5, 9, 2, 4, 3, 2, 2, 0, 4, 7, 4, 2, 2, 2, 2, 4, 2, 14, 4, 7, 2, 4, 4, 0, 13, 4, 8, 8, 4, 2, 4, 8, 14, 4, 4, 8, 3, 7, 13, 0, 5, 8, 11, 2, 3, 5, 9, 14, 4, 7, 10, 5, 4, 4, 5, 0, 16, 17, 4, 3, 5, 5, 4, 53, 53, 16, 8, 2, 8, 8, 16, 0, 26, 8, 2, 4, 8, 8, 16, 16, 26, 3, 2, 8, 11, 17, 26, 0, 2, 3, 3, 9, 10, 16, 51, 26, 33, 2, 4, 2, 4, 8, 2, 0, 33, 33, 33, 38, 48, 33, 40, 3, 2, 2, 3, 3, 2, 3, 33, 0, 33, 33, 38, 33, 51, 42, 5, 4, 4, 5, 5, 4, 3, 33, 33, 0, 33, 38, 53, 53, 33, 9, 2, 8, 9, 5, 8, 9, 33, 33, 33, 0, 40, 33, 33, 40, 2, 14, 14, 14, 4, 8, 10, 38, 38, 38, 40, 0, 38, 38, 42, 4, 4, 4, 4, 53, 16, 16, 48, 33, 53, 33, 38, 0, 53, 48, 3, 7, 4, 7, 53, 16, 51, 33, 51, 53, 33, 38, 53, 0, 50, 2, 2, 8, 10, 16, 26, 26, 40, 42, 33, 40, 42, 48, 50, 0]

def P (k : Fin 15) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 15) : Fin 6 → Bool := pt (Z.getD (15 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 15, Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 15, k ≠ l → Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296)
    (∑ i : Fin 6, if Q k l i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem span_ok : ∀ k l : Fin 15, k ≠ l → ∀ i : Fin 6, Q k l i = P k i ∨ P k i ≠ P l i := by decide +kernel

theorem val_inj (a b : Bool) (h : (if a then (1 : Fin 3) else 0) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem span {c : Fin 6 → Fin 3} {a b z : Fin 6 → Bool} (h : ∀ i, z i = a i ∨ a i ≠ b i)
    (ha : ∀ i, c i = (2 : Fin 3) ∨ c i = (if a i then 1 else 0))
    (hb : ∀ i, c i = (2 : Fin 3) ∨ c i = (if b i then 1 else 0)) :
    ∀ i, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases ha i with h1 | h1
  · exact Or.inl h1
  · rcases hb i with h2 | h2
    · exact Or.inl h2
    · rcases h i with h3 | h3
      · right; rw [h3]; exact h1
      · exact absurd (val_inj _ _ (h1.symm.trans h2)) h3

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    15 ≤ cover.card := by
  have hc : ∀ k : Fin 15, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P k i then 1 else 0) :=
    fun k => (hiff (P k)).1 (ones_ok k)
  choose f hf hcov using hc
  have hinj : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have hz := span (span_ok k l hne) (hcov k) (by rw [hkl]; exact hcov l)
    have h1 := (hiff (Q k l)).2 ⟨f k, hf k, hz⟩
    rw [zeros_ok k l hne] at h1
    exact Bool.false_ne_true h1
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := cover) (by intro k _; exact hf k)
    (by intro a _ b _ h; exact hinj h)
  simpa using this

end PEqualNP.Outside.L_lib_7258_aux

theorem PEqualNP.Outside.L_lib_7258 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2612564035 : Nat) + (265310909 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_7258_aux.main cover hiff
  omega
