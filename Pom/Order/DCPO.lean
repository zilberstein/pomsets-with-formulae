import DomainTheory.Markowsky

import Pom.Order.DirectedSup

/-!
# Pomsets are chain complete

`Pom l` is an `OmegaCompletePartialOrder` whenever `l` is a Scott compact `DCPO`
(see `Pom.Order.OmegaCompletePartialOrder`). Here we upgrade this to chain completeness: every
nonempty chain of pomsets has a least upper bound.

The proof follows the same idea as `exists_lpo_chain_of_pom_chain`: we pick representatives of
the pomsets in the chain that are coherent, in the sense that they form a chain of `Lpo`s, and
then we use the fact that `Lpo l` is a `DCPO` to take the supremum of those representatives.
Instead of building the family of representatives by transfinite recursion, we obtain it from
Zorn's lemma, applied to the collection of *placed* chains of representatives
(see `Pom.Order.Placed`): the placement invariant is exactly what is needed to guarantee both
that a chain of representatives can always be extended (there are always unused nodes) and that
the invariant is preserved when passing to the union of a chain of such families, which is what
makes the Zorn argument (equivalently, the limit stages of a transfinite recursion) go through.
-/

open OmegaCompletePartialOrder

variable {l : Type} [DCPO l] [OrderBot l]

namespace Pom

/-- A family of `Lpo`s which is a chain, all of whose members are placed and represent pomsets
belonging to `S`. -/
def IsPlacedRepChain (S : Set (Pom l)) (L : Set (Lpo l)) : Prop :=
  (∀ α ∈ L, Pom.mk α ∈ S ∧ Lpo.Placed α) ∧ IsChain (· ≤ ·) L

lemma isPlacedRepChain_sUnion {S : Set (Pom l)} {c : Set (Set (Lpo l))}
    (hc : ∀ L ∈ c, IsPlacedRepChain S L) (hchain : IsChain (· ⊆ ·) c) :
    IsPlacedRepChain S (⋃₀ c) := by
  constructor
  · rintro α ⟨L, hL, hα⟩; exact (hc L hL).1 α hα
  · rintro x ⟨L₁, hL₁, hx⟩ y ⟨L₂, hL₂, hy⟩ hxy
    rcases hchain.total hL₁ hL₂ with h | h
    · exact (hc L₂ hL₂).2 (h hx) hy hxy
    · exact (hc L₁ hL₁).2 hx (h hy) hxy

/-- Every nonempty set of pomsets admits a maximal placed chain of representatives, and that
chain is nonempty. -/
lemma exists_maximal_placed_rep_chain (S : Set (Pom l)) (hne : S.Nonempty) :
    ∃ M : Set (Lpo l), M.Nonempty ∧ IsPlacedRepChain S M ∧
      ∀ L, IsPlacedRepChain S L → M ⊆ L → L ⊆ M := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨α₀, hα₀, hpl₀⟩ := Lpo.exists_placed_mem p
  have hsingle : IsPlacedRepChain S {α₀} := by
    constructor
    · rintro α rfl; exact ⟨hα₀ ▸ hp, hpl₀⟩
    · rintro x rfl y rfl hne; exact absurd rfl hne
  obtain ⟨M, hsub, hmax⟩ :=
    zorn_subset_nonempty { L | IsPlacedRepChain S L }
      (fun c hc hchain _ ↦
        ⟨⋃₀ c, isPlacedRepChain_sUnion (fun L hL ↦ hc hL) hchain,
          fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
      {α₀} hsingle
  exact ⟨M, ⟨α₀, hsub rfl⟩, hmax.1, fun L hL hML ↦ hmax.2 hL hML⟩

/-- **Every nonempty chain of pomsets has a least upper bound.** -/
theorem exists_isLUB_of_isChain [ScottCompact l] {S : Set (Pom l)} (hne : S.Nonempty)
    (hchain : IsChain (· ≤ ·) S) : ∃ s, IsLUB S s := by
  classical
  obtain ⟨M, hMne, hM, hmax⟩ := exists_maximal_placed_rep_chain S hne
  have hdir : DirectedOn (· ≤ ·) M := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · exact ⟨x, hx, le_refl _, le_refl _⟩
    · rcases hM.2 hx hy hxy with h | h
      · exact ⟨y, hy, h, le_refl _⟩
      · exact ⟨x, hx, le_refl _, h⟩
  let dM : DSet (Lpo l) := ⟨M, hdir, hMne⟩
  have hmem : ∀ α, α ∈ M → α ∈ dM := fun _ hα ↦ hα
  have hplM : Lpo.Placed dM.dSup := Lpo.Placed.dSup (fun α hα ↦ (hM.1 α hα).2)
  have hlub : IsLUB (Pom.mk '' M) (Pom.mk dM.dSup) := lpo_dSet_pom_lub dM
  refine ⟨Pom.mk dM.dSup, ?_, ?_⟩
  · -- `Pom.mk dM.dSup` is an upper bound of `S`
    intro q hq
    by_contra hcon
    -- otherwise every member of the chain of representatives lies strictly below `q`
    have hqub : ∀ α ∈ M, Pom.mk α ≤ q := by
      intro α hα
      rcases eq_or_ne (Pom.mk α) q with heq | hne'
      · exact le_of_eq heq
      · rcases hchain (hM.1 α hα).1 hq hne' with h | h
        · exact h
        · exact absurd (h.trans (hlub.1 (Set.mem_image_of_mem _ hα))) hcon
    have hle : Pom.mk dM.dSup ≤ q :=
      hlub.2 (by rintro _ ⟨α, hα, rfl⟩; exact hqub α hα)
    -- so the family of representatives can be extended by a representative of `q`
    obtain ⟨β, hβ, hleβ, hplβ⟩ := Lpo.exists_placed_le hplM hle
    have hβub : ∀ z ∈ M, z ≤ β := fun z hz ↦ (DSet.le_dSup (hmem z hz)).trans hleβ
    have hM' : IsPlacedRepChain S (insert β M) := by
      constructor
      · rintro α hα
        rcases Set.eq_or_mem_of_mem_insert hα with rfl | hα
        · exact ⟨hβ ▸ hq, hplβ⟩
        · exact hM.1 α hα
      · rintro x hx y hy hxy
        rcases Set.eq_or_mem_of_mem_insert hx with rfl | hx' <;>
          rcases Set.eq_or_mem_of_mem_insert hy with rfl | hy'
        · exact absurd rfl hxy
        · exact Or.inr (hβub y hy')
        · exact Or.inl (hβub x hx')
        · exact hM.2 hx' hy' hxy
    -- contradicting maximality
    have hβM : β ∈ M := hmax _ hM' (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hcon (le_of_eq_of_le hβ (hlub.1 (Set.mem_image_of_mem _ hβM)))
  · -- and it is the least such upper bound
    intro u hu
    refine hlub.2 ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hu (hM.1 α hα).1

end Pom

noncomputable instance instChainCompletePartialOrderPom {l : Type}
    [DCPO l] [OrderBot l] [ScottCompact l] :
    ChainCompletePartialOrder (Pom l) where
  cSup c :=
    /- Main idea: construct a NonEmptyChain of Lpo's in a similar manner to
    `exists_lpo_chain_of_pom_chain`, but this time we must use transfinite induction one the
    size of `c`. The base case and successor cases should be similar to the omega-chain variants.
    For the case where the length is a limit ordinal, we can use the fact that Pom is an
    OmegaCompletePartialOrder to get the supremum of the chain up to that point
    -/
    -- The transfinite recursion is packaged as a Zorn's lemma argument, see
    -- `Pom.exists_isLUB_of_isChain`.
    (Pom.exists_isLUB_of_isChain c.Nonempty' c.isChain').choose
  le_cSup c _ hx := (Pom.exists_isLUB_of_isChain c.Nonempty' c.isChain').choose_spec.1 hx
  cSup_le c _ h := (Pom.exists_isLUB_of_isChain c.Nonempty' c.isChain').choose_spec.2 h

noncomputable instance {l : Type} [DCPO l] [OrderBot l] [ScottCompact l] : DCPO (Pom l) :=
  DCPO.of_ChainCompletePartialOrder instChainCompletePartialOrderPom
