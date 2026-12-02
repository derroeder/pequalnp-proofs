import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7024_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [0, 3, 5, 6, 12, 17, 23, 26, 34, 36, 40, 45, 48, 51, 53, 57, 60]

def Z : List Nat := [0, 1, 1, 4, 4, 1, 1, 24, 32, 4, 32, 1, 32, 1, 1, 1, 4, 1, 0, 1, 7, 1, 1, 7, 11, 35, 1, 1, 1, 1, 35, 1, 1, 1, 1, 1, 0, 4, 4, 1, 7, 1, 1, 4, 1, 37, 1, 1, 21, 1, 4, 4, 7, 4, 0, 4, 1, 7, 14, 38, 4, 4, 4, 4, 7, 4, 1, 4, 4, 1, 4, 4, 0, 1, 4, 14, 4, 4, 44, 44, 4, 1, 4, 9, 44, 1, 1, 1, 1, 1, 0, 21, 24, 1, 1, 1, 1, 49, 49, 21, 49, 20, 1, 7, 7, 7, 4, 21, 0, 22, 7, 4, 1, 7, 20, 55, 21, 21, 20, 24, 11, 1, 14, 14, 24, 22, 0, 50, 4, 24, 9, 24, 27, 20, 24, 24, 32, 35, 1, 38, 4, 1, 7, 50, 0, 32, 32, 32, 32, 35, 32, 32, 32, 4, 1, 4, 4, 4, 1, 4, 4, 32, 0, 32, 37, 32, 32, 37, 32, 44, 32, 1, 1, 4, 44, 1, 1, 24, 32, 32, 0, 41, 32, 32, 32, 41, 44, 1, 1, 37, 4, 44, 1, 7, 9, 32, 37, 41, 0, 32, 33, 37, 41, 44, 32, 1, 1, 4, 4, 49, 20, 24, 32, 32, 32, 32, 0, 49, 49, 49, 52, 1, 35, 1, 7, 1, 49, 55, 27, 35, 32, 32, 33, 49, 0, 49, 49, 49, 1, 1, 21, 4, 4, 21, 21, 20, 32, 37, 32, 37, 49, 49, 0, 49, 52, 1, 1, 1, 1, 9, 49, 21, 24, 32, 32, 41, 41, 49, 49, 49, 0, 56, 4, 1, 4, 4, 44, 20, 20, 24, 32, 44, 44, 44, 52, 49, 52, 56, 0]

def P (k : Fin 17) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 17) : Fin 6 → Bool := pt (Z.getD (17 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 17, Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 17, k ≠ l → Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296)
    (∑ i : Fin 6, if Q k l i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem span_ok : ∀ k l : Fin 17, k ≠ l → ∀ i : Fin 6, Q k l i = P k i ∨ P k i ≠ P l i := by decide +kernel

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
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    17 ≤ cover.card := by
  have hc : ∀ k : Fin 17, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P k i then 1 else 0) :=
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

end PEqualNP.Outside.L_lib_7024_aux

theorem PEqualNP.Outside.L_lib_7024 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3599709549 : Nat) + (841590036 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_7024_aux.main cover hiff
  omega
