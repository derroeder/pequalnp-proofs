import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6584_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [1, 7, 11, 19, 20, 25, 26, 31, 35, 36, 40, 47, 48, 59, 60]

def Z : List Nat := [0, 3, 3, 3, 0, 17, 0, 3, 3, 0, 0, 3, 0, 3, 0, 3, 0, 3, 3, 21, 3, 2, 15, 3, 37, 0, 15, 0, 3, 14, 3, 3, 0, 3, 0, 27, 27, 15, 3, 0, 41, 15, 0, 27, 14, 3, 3, 3, 0, 17, 17, 18, 27, 3, 0, 0, 3, 17, 27, 17, 0, 21, 0, 17, 0, 17, 18, 21, 0, 52, 0, 14, 52, 17, 52, 17, 3, 27, 17, 17, 0, 27, 27, 3, 0, 41, 15, 17, 27, 56, 0, 2, 27, 18, 18, 27, 0, 27, 2, 0, 56, 14, 18, 27, 30, 3, 15, 15, 27, 21, 27, 27, 0, 3, 14, 14, 15, 17, 27, 30, 3, 3, 3, 3, 0, 3, 2, 3, 0, 37, 41, 39, 49, 43, 37, 0, 37, 0, 0, 52, 0, 0, 14, 37, 0, 44, 37, 52, 37, 44, 0, 0, 41, 0, 0, 41, 56, 14, 41, 44, 0, 41, 56, 41, 44, 3, 15, 15, 3, 14, 15, 14, 15, 39, 37, 41, 0, 37, 43, 44, 0, 0, 0, 17, 52, 17, 18, 17, 49, 52, 56, 37, 0, 49, 52, 3, 3, 27, 27, 17, 27, 27, 27, 43, 37, 41, 43, 49, 0, 56, 0, 14, 14, 17, 52, 56, 30, 30, 37, 44, 44, 44, 52, 56, 0]

def P (k : Fin 15) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 15) : Fin 6 → Bool := pt (Z.getD (15 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 15, Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 15, k ≠ l → Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296)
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
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296)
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

end PEqualNP.Outside.L_lib_6584_aux

theorem PEqualNP.Outside.L_lib_6584 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3080273906 : Nat) + (940410207 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_6584_aux.main cover hiff
  omega
