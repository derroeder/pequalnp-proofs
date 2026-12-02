import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6660_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [1, 11, 12, 18, 21, 24, 31, 34, 40, 47, 49, 52, 55, 59, 61, 62]

def Z : List Nat := [0, 3, 0, 0, 5, 0, 3, 0, 0, 3, 17, 0, 3, 3, 5, 0, 3, 0, 10, 3, 3, 10, 27, 3, 10, 43, 3, 0, 3, 27, 13, 10, 0, 10, 0, 0, 4, 28, 13, 0, 44, 13, 0, 4, 4, 10, 13, 28, 0, 3, 0, 0, 16, 16, 27, 50, 0, 3, 16, 16, 50, 27, 16, 50, 5, 3, 4, 16, 0, 16, 29, 0, 0, 5, 17, 20, 53, 17, 29, 20, 0, 10, 28, 16, 16, 0, 25, 0, 56, 10, 16, 16, 16, 25, 25, 28, 3, 27, 13, 27, 29, 25, 0, 3, 10, 63, 17, 20, 63, 27, 29, 63, 0, 3, 0, 50, 0, 0, 3, 0, 32, 39, 32, 32, 39, 43, 32, 50, 0, 10, 44, 0, 0, 56, 10, 32, 0, 43, 32, 32, 32, 43, 44, 44, 3, 43, 13, 3, 5, 10, 63, 39, 43, 0, 37, 37, 39, 43, 63, 63, 17, 3, 0, 16, 17, 16, 17, 32, 32, 37, 0, 48, 53, 57, 53, 48, 0, 0, 4, 16, 20, 16, 20, 32, 32, 37, 48, 0, 53, 48, 53, 60, 3, 3, 4, 50, 53, 16, 63, 39, 32, 39, 53, 53, 0, 63, 53, 63, 3, 27, 10, 27, 17, 25, 27, 43, 43, 43, 57, 48, 63, 0, 57, 58, 5, 13, 13, 16, 29, 25, 29, 32, 44, 63, 53, 53, 53, 57, 0, 60, 0, 10, 28, 50, 20, 28, 63, 50, 44, 63, 48, 60, 63, 58, 60, 0]

def P (k : Fin 16) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 16) : Fin 6 → Bool := pt (Z.getD (16 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 16, Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 16, k ≠ l → Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296)
    (∑ i : Fin 6, if Q k l i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem span_ok : ∀ k l : Fin 16, k ≠ l → ∀ i : Fin 6, Q k l i = P k i ∨ P k i ≠ P l i := by decide +kernel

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
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    16 ≤ cover.card := by
  have hc : ∀ k : Fin 16, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P k i then 1 else 0) :=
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

end PEqualNP.Outside.L_lib_6660_aux

theorem PEqualNP.Outside.L_lib_6660 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3320634246 : Nat) + (1759176542 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_6660_aux.main cover hiff
  omega
