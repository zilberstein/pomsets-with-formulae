import Pom.Order.Placed

/-!
# Suprema of directed families of `Lpo`s, viewed as pomsets

`Lpo l` is a `DCPO` whenever `l` is, so any directed family of `Lpo`s has a supremum. This file
shows that the pomset of such a supremum is the least upper bound of the pomsets of the members
of the family. These are the directed-set analogues of `upper_bound_of_compact` and
`lpo_chain_pom_chain_lub`, which are stated for `ω`-chains.
-/

open Cardinal OmegaCompletePartialOrder

variable {l : Type} [DCPO l] [OrderBot l] [ScottCompact l]

/-- Every finite truncation of the supremum of a directed family of `Lpo`s is already below one
of the members of the family. -/
lemma upper_bound_of_compact_dSet (d : DSet (Lpo l)) (n : ℕ) :
    ∃ γ ∈ d, (d.dSup).trunc n ≤ γ := by
  classical
  let X := ((d.dSup).trunc n).nodes
  have h : ∀ x : ↑X, ∃ α : Lpo l, α ∈ d ∧ x.val ∈ α.nodes ∧
      ((d.dSup).trunc n).lab x ≤ α.lab x := by
    intro ⟨x, hx, hlev⟩
    have hx' : x ∈ ⋃ α ∈ d.carrier, α.nodes := hx
    simp only [Set.mem_iUnion, exists_prop] at hx'
    obtain ⟨α, hα, hx⟩ := hx'
    have ⟨ℓ, hmem, hlab⟩ :=
      ScottCompact.scottCompact ((d.dSup).lab x)
        (d.image _ (lab_monotone x))
        (by refine le_of_eq ?_; rfl)
    obtain ⟨β, hβ, rfl⟩ := (Set.mem_image _ _ _).mp hmem
    obtain ⟨γ, hγ, hαγ, hβγ⟩ := d.directed _ hα _ hβ
    refine ⟨γ, hγ, hαγ.nodes hx, ?_⟩
    exact ((Lpo.trunc_le _ _).lab _).trans (hlab.trans (hβγ.lab _))
  choose f hfd hfmem hflab using h
  have hXfin : X.Finite := ((d.dSup).trunc n).property
  have : Finite ↑X := hXfin.to_subtype
  obtain ⟨γ, hγ, hub⟩ :=
    DSet.finite_upper_bound (d := d) (s := Set.range f)
      (by rintro _ ⟨x, rfl⟩; exact hfd x) (Set.finite_range f)
  refine ⟨γ, hγ, ?_⟩
  have hnodes : X ⊆ γ.nodes := by
    intro x hx
    exact (hub (Set.mem_range_self (⟨x, hx⟩ : ↑X))).nodes (hfmem ⟨x, hx⟩)
  constructor
  · exact hnodes
  · intro x hx y hrel
    refine (Lpo.trunc_le _ _).downcl x hx y ?_
    exact le_rel (DSet.le_dSup hγ) hrel
  · intro x hx y hy
    exact
      ((Lpo.trunc_le _ _).rel _ hx _ hy).trans
        (((DSet.le_dSup hγ).rel _ (hnodes hx) _ (hnodes hy)).symm)
  · intro x; by_cases hx : x ∈ X
    · exact (hflab ⟨x, hx⟩).trans ((hub (Set.mem_range_self (⟨x, hx⟩ : ↑X))).lab x)
    · refine le_of_eq_of_le ?_ bot_le
      exact ((d.dSup).trunc n).val.property.lab_dom _ hx
  · intro x hx
    refine ((Lpo.trunc_le (d.dSup) n).form x hx).trans ?_
    exact ((DSet.le_dSup hγ).form _ (hnodes hx)).symm
  · intro x hx
    rcases (Lpo.trunc_le _ n).succ _ ((DSet.le_dSup hγ).nodes hx) with hx' | ⟨z, hbot, hrel⟩
    · left; exact hx'
    · right; refine ⟨z, hbot, ?_⟩
      refine ((DSet.le_dSup hγ).rel _ ?_ _ hx).mpr hrel
      exact (DSet.le_dSup hγ).downcl _ hx _ hrel

/-- The pomset of the supremum of a directed family of `Lpo`s is the least upper bound of the
pomsets of the members of the family. -/
lemma lpo_dSet_pom_lub (d : DSet (Lpo l)) :
    IsLUB (Pom.mk '' d.carrier) (Pom.mk (d.dSup)) := by
  constructor
  · rintro p ⟨α, hα, rfl⟩
    exact ⟨α, rfl, d.dSup, rfl, DSet.le_dSup hα⟩
  · intro p hp
    refine pom_ge_iff_ge_fin ?_; intro n
    rw [Pom.trunc_mk, Pomfin.mk_to_pom]
    obtain ⟨γ, hγ, hle⟩ := upper_bound_of_compact_dSet d n
    refine le_trans ⟨(d.dSup).trunc n, ?_, γ, rfl, hle⟩ (hp (Set.mem_image_of_mem _ hγ))
    refine Quotient.eq_iff_equiv.mpr ?_; rfl
