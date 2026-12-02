import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6980_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [7, 8, 11, 13, 16, 19, 26, 31, 32, 35, 46, 49, 52, 56, 59]

def Z : List Nat := [0, 1, 3, 5, 1, 3, 2, 15, 1, 3, 14, 1, 4, 1, 3, 1, 0, 10, 12, 24, 1, 10, 10, 40, 1, 10, 1, 4, 24, 10, 3, 10, 0, 15, 1, 3, 10, 15, 1, 3, 10, 1, 1, 10, 27, 5, 12, 15, 0, 1, 1, 10, 15, 1, 1, 12, 1, 4, 12, 15, 1, 24, 1, 1, 0, 17, 24, 17, 48, 1, 2, 17, 48, 24, 17, 3, 1, 3, 1, 17, 0, 27, 27, 1, 3, 2, 17, 17, 17, 27, 2, 10, 10, 10, 24, 27, 0, 27, 2, 2, 10, 17, 22, 24, 27, 15, 10, 15, 15, 17, 27, 27, 0, 1, 3, 14, 17, 21, 24, 27, 1, 40, 1, 1, 48, 1, 2, 1, 0, 33, 34, 33, 48, 40, 33, 3, 1, 3, 1, 1, 3, 2, 3, 33, 0, 34, 33, 33, 33, 51, 14, 10, 10, 12, 2, 2, 10, 14, 34, 34, 0, 33, 44, 40, 42, 1, 1, 1, 1, 17, 17, 17, 17, 33, 33, 33, 0, 48, 48, 51, 4, 4, 1, 4, 48, 17, 22, 21, 48, 33, 44, 48, 0, 48, 48, 1, 24, 10, 12, 24, 17, 24, 24, 40, 33, 40, 48, 48, 0, 58, 3, 10, 27, 15, 17, 27, 27, 27, 33, 51, 42, 51, 48, 58, 0]

def P (k : Fin 15) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 15) : Fin 6 → Bool := pt (Z.getD (15 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 15, Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 15, k ≠ l → Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296)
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
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296)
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

end PEqualNP.Outside.L_lib_6980_aux

theorem PEqualNP.Outside.L_lib_6980 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3835505601 : Nat) + (2071096025 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_6980_aux.main cover hiff
  omega
