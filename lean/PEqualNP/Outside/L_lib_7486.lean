import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7486 : (∀ (m w : ℕ) (F : Finset (Fin m × Bool) → Prop) (P : Finset (Fin m × Bool)),
  (∀ x : Fin m, ¬((x, true) ∈ P ∧ (x, false) ∈ P)) →
  let Clause : Type := Finset (Fin m × Bool)
  let ResClosed : ℕ → (Clause → Prop) → (Clause → Prop) → Prop :=
    fun k A R =>
      (∀ C : Clause, A C → C.card ≤ k → R C) ∧
      (∀ C D : Clause, R C → C ⊆ D → D.card ≤ k → R D) ∧
      (∀ (C₁ C₂ : Clause) (x : Fin m),
        R C₁ → R C₂ → (x, true) ∈ C₁ → (x, false) ∈ C₂ →
        ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))).card ≤ k →
        R ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))))
  let F_P : Clause → Prop := fun C => F C ∨ ∃ l ∈ P, C = ({(l.1, !l.2)} : Clause)
  (∀ R : Clause → Prop, ResClosed w F_P R → R (∅ : Clause)) →
  (∀ R : Clause → Prop, ResClosed (w + P.card) F R → R P)) := by
  intro m w F P hP Clause ResClosed F_P h R hR
  obtain ⟨ax, wk, rs⟩ := hR
  have cP : ∀ E : Finset (Fin m × Bool), E.card ≤ w → (E ∪ P).card ≤ w + P.card := fun E hE =>
    (Finset.card_union_le E P).trans (Nat.add_le_add_right hE _)
  have key := h (fun C => R (C ∪ P) ∨ ∃ l ∈ P, (l.1, !l.2) ∈ C) ⟨?_, ?_, ?_⟩
  · rcases key with k | ⟨l, _, hl⟩
    · rwa [Finset.empty_union] at k
    · exact absurd hl (Finset.notMem_empty _)
  · rintro C hC hc
    rcases hC with hF | ⟨l, hl, rfl⟩
    · exact Or.inl (wk C (C ∪ P) (ax C hF (hc.trans (Nat.le_add_right _ _))) Finset.subset_union_left (cP C hc))
    · exact Or.inr ⟨l, hl, Finset.mem_singleton_self _⟩
  · rintro C D hC hCD hD
    rcases hC with k | ⟨l, hl, hm⟩
    · exact Or.inl (wk _ _ k (Finset.union_subset_union_left hCD) (cP D hD))
    · exact Or.inr ⟨l, hl, hCD hm⟩
  · rintro C₁ C₂ x h1 h2 m1 m2 hE
    have hEP := cP _ hE

    by_cases pt : (x, true) ∈ P
    · rcases h1 with k1 | ⟨l, hl, hm⟩
      · refine Or.inl (wk _ _ k1 ?_ hEP)
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · by_cases e : y = (x, true)
          · exact Finset.mem_union_right _ (e ▸ pt)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hy⟩))
        · exact Finset.mem_union_right _ hy
      · refine Or.inr ⟨l, hl, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hm⟩)⟩
        intro e
        have e1 : l.1 = x := congrArg Prod.fst e
        have e2 : l.2 = false := by have := congrArg Prod.snd e; simpa using this
        exact hP x ⟨pt, by rw [← e1, ← e2]; exact hl⟩
    · by_cases pf : (x, false) ∈ P
      · rcases h2 with k2 | ⟨l, hl, hm⟩
        · refine Or.inl (wk _ _ k2 ?_ hEP)
          intro y hy
          rcases Finset.mem_union.mp hy with hy | hy
          · by_cases e : y = (x, false)
            · exact Finset.mem_union_right _ (e ▸ pf)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e, hy⟩))
          · exact Finset.mem_union_right _ hy
        · refine Or.inr ⟨l, hl, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hm⟩)⟩
          intro e
          have e1 : l.1 = x := congrArg Prod.fst e
          have e2 : l.2 = true := by have := congrArg Prod.snd e; simpa using this
          exact pt (by rw [← e1, ← e2]; exact hl)
      · rcases h1 with k1 | ⟨l, hl, hm⟩
        · rcases h2 with k2 | ⟨l, hl, hm⟩
          · have e : (((C₁ ∪ P).erase (x, true)) ∪ ((C₂ ∪ P).erase (x, false))) = ((C₁.erase (x, true)) ∪ (C₂.erase (x, false))) ∪ P := by
              rw [Finset.erase_union_distrib, Finset.erase_union_distrib, Finset.erase_eq_of_notMem pt, Finset.erase_eq_of_notMem pf]
              ext y; simp only [Finset.mem_union]; tauto
            have := rs (C₁ ∪ P) (C₂ ∪ P) x k1 k2 (Finset.mem_union_left _ m1) (Finset.mem_union_left _ m2) (by rw [e]; exact hEP)
            rw [e] at this
            exact Or.inl this
          · refine Or.inr ⟨l, hl, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hm⟩)⟩
            intro e
            have e1 : l.1 = x := congrArg Prod.fst e
            have e2 : l.2 = true := by have := congrArg Prod.snd e; simpa using this
            exact pt (by rw [← e1, ← e2]; exact hl)
        · refine Or.inr ⟨l, hl, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hm⟩)⟩
          intro e
          have e1 : l.1 = x := congrArg Prod.fst e
          have e2 : l.2 = false := by have := congrArg Prod.snd e; simpa using this
          exact pf (by rw [← e1, ← e2]; exact hl)

