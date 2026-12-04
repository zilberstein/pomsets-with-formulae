import Pom.Order.OmegaCompletePartialOrder

/-!
# Placed Lpos

In order to compute the supremum of an arbitrary (possibly transfinite) chain of pomsets, we
need to choose representatives of each pomset in the chain in a coherent way, that is, a family
of `Lpo`s that is increasing in the `Lpo` order. Since the `Lpo` order can only be extended when
there are unused nodes available, we must make sure that the representatives never exhaust the
supply of nodes. This is done by *placing* the nodes: we split `Node` into infinitely many
infinite columns, and require that every node of an `Lpo` lies in the column indexed by its
level. Since every level of an `Lpo` is finite, a placed `Lpo` always leaves infinitely many
free nodes in every column, and — crucially — this property is preserved by unions of directed
families of placed `Lpo`s.
-/

open OmegaCompletePartialOrder

namespace Lpo

/-- The column in which a node lies. -/
def col (x : Node) : ℕ := (Nat.unpair x).1

/-- The `j`th column of nodes. -/
def Col (j : ℕ) : Set Node := { x : Node | col x = j }

lemma col_infinite (j : ℕ) : (Col j).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ (Nat.pair j k : Node)) ?_ ?_
  · intro k k' h
    have := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq, true_and] at this
    exact this
  · intro k; show col (Nat.pair j k) = j; simp only [col, Nat.unpair_pair]

/-- An `Lpo` is *placed* if every one of its nodes lies in the column indexed by its level. -/
def Placed {l : Type} [Bot l] (α : Lpo l) : Prop :=
  ∀ x ∈ α.nodes, α.rel.lev x = (col x : ℕ∞)

namespace Placed

variable {l : Type} [Bot l] {α : Lpo l}

lemma col_finite (h : Placed α) (j : ℕ) : (α.nodes ∩ Col j).Finite := by
  refine Set.Finite.subset (α.property.rel.fin_lev j) ?_
  rintro x ⟨hx, hcol⟩
  refine ⟨hx, ?_⟩
  have hlev := h x hx
  rw [Set.mem_setOf_eq.mp hcol] at hlev
  exact hlev

lemma col_diff_infinite (h : Placed α) (j : ℕ) : (Col j \ α.nodes).Infinite := by
  refine Set.Infinite.mono ?_ ((col_infinite j).sdiff (h.col_finite j))
  intro x ⟨hx, hx'⟩
  exact ⟨hx, fun hc ↦ hx' ⟨hc, hx⟩⟩

lemma compl_infinite (h : Placed α) : (α.nodes).compl.Infinite := by
  refine Set.Infinite.mono ?_ (h.col_diff_infinite 0)
  intro x ⟨_, hx⟩; exact hx

end Placed

/-- Every `Lpo` can be permuted into a placed one, in a way that leaves a given already placed
subset of its nodes fixed. -/
lemma exists_placed_permutation {l : Type} [Bot l] (β : Lpo l) (A : Set Node)
    (hA : A ⊆ β.nodes) (hpl : ∀ x ∈ A, β.rel.lev x = (col x : ℕ∞)) :
    ∃ (Y : Set Node) (e : β.nodes ≃ Y),
      (∀ x : β.nodes, x.val ∈ A → (e x).val = x.val) ∧ Placed (β.permute e) := by
  classical
  -- the level of a node, as a natural number
  set lv : Node → ℕ := fun x ↦ (β.rel.lev x).toNat with hlvdef
  have hlv : ∀ x ∈ β.nodes, β.rel.lev x = (lv x : ℕ∞) := by
    intro x hx; obtain ⟨n, hn⟩ := lev_finite hx
    simp only [hlvdef, hn, ENat.toNat_coe]
  -- there is always room left in every column
  have hfin : ∀ j : ℕ, (A ∩ Col j).Finite := by
    intro j; refine Set.Finite.subset (β.property.rel.fin_lev j) ?_
    rintro x ⟨hx, hcol⟩
    refine ⟨hA hx, ?_⟩
    have hlev := hpl x hx
    rw [Set.mem_setOf_eq.mp hcol] at hlev
    exact hlev
  have hT : ∀ j : ℕ, (Col j \ A).Infinite := by
    intro j
    refine Set.Infinite.mono ?_ ((col_infinite j).sdiff (hfin j))
    intro x ⟨hx, hx'⟩; exact ⟨hx, fun hc ↦ hx' ⟨hc, hx⟩⟩
  -- the placement map
  set f : β.nodes → Node := fun x ↦
    if x.val ∈ A then x.val
    else (Set.Infinite.natEmbedding _ (hT (lv x.val)) x.val).val with hfdef
  have hfA : ∀ x : β.nodes, x.val ∈ A → f x = x.val := by
    intro x hx; simp only [hfdef, hx, if_pos]
  have hfnA : ∀ x : β.nodes, x.val ∉ A → f x ∈ Col (lv x.val) \ A := by
    intro x hx; simp only [hfdef, hx, if_neg, not_false_eq_true]
    exact Subtype.coe_prop _
  have hcol : ∀ x : β.nodes, col (f x) = lv x.val := by
    intro x; by_cases hx : x.val ∈ A
    · rw [hfA x hx]
      have := hpl x.val hx
      rw [hlv x.val (hA hx)] at this
      exact (Nat.cast_injective this).symm
    · exact Set.mem_setOf_eq.mp (hfnA x hx).1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hlvxy : lv x.val = lv y.val := by rw [← hcol x, ← hcol y, hxy]
    by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A
    · refine Subtype.ext ?_; rw [← hfA x hx, ← hfA y hy, hxy]
    · exfalso; refine (hfnA y hy).2 ?_; rw [← hxy, hfA x hx]; exact hx
    · exfalso; refine (hfnA x hx).2 ?_; rw [hxy, hfA y hy]; exact hy
    · refine Subtype.ext ?_
      simp only [hfdef, if_neg hx, if_neg hy] at hxy
      rw [hlvxy] at hxy
      exact (Set.Infinite.natEmbedding _ (hT (lv y.val))).injective (Subtype.ext hxy)
  refine ⟨Set.range f, Equiv.ofInjective f hfinj, ?_, ?_⟩
  · intro x hx; exact hfA x hx
  · intro y hy
    simp only [permute, nodes] at hy
    obtain ⟨x, rfl⟩ := Set.mem_range.mp hy
    have hlev := permute_lev (Equiv.ofInjective f hfinj) x.property
    have heq : (Equiv.ofInjective f hfinj) ⟨x.val, x.property⟩ = ⟨f x, Set.mem_range_self x⟩ := by
      simp only [Equiv.ofInjective_apply, Subtype.coe_eta]
    rw [heq] at hlev
    rw [← hlev, hlv x.val x.property, hcol x]

/-- Every pomset has a placed representative. -/
lemma exists_placed_mem {l : Type} [PartialOrder l] [OrderBot l] (p : Pom l) :
    ∃ α ∈ p, Placed α := by
  obtain ⟨β, rfl⟩ := p.exists_rep
  obtain ⟨Y, e, _, hp⟩ :=
    exists_placed_permutation β ∅ (Set.empty_subset _) (by rintro _ ⟨⟩)
  exact ⟨β.permute e, Quotient.eq_iff_equiv.mpr ⟨e, rfl⟩, hp⟩

/-- A placed representative can always be extended to a placed representative of any larger
pomset. -/
lemma exists_placed_le {l : Type} [PartialOrder l] [OrderBot l] {α : Lpo l} {q : Pom l}
    (hα : Placed α) (hle : Pom.mk α ≤ q) : ∃ β ∈ q, α ≤ β ∧ Placed β := by
  obtain ⟨β₀, hβ₀, hle₀⟩ := Pom.le_lpo hα.compl_infinite hle
  obtain ⟨Y, e, hfix, hp⟩ :=
    exists_placed_permutation β₀ α.nodes hle₀.nodes
      (fun x hx ↦ by rw [← lev_isotone hle₀ hx]; exact hα x hx)
  refine ⟨β₀.permute e, hβ₀.trans (Quotient.eq_iff_equiv.mpr ⟨e, rfl⟩), ?_, hp⟩
  have hext : PermExt (Equiv.refl α.nodes) e :=
    ⟨hle₀.nodes, fun x ↦ (hfix ⟨x.val, hle₀.nodes x.property⟩ x.property).symm⟩
  exact le_of_eq_of_le (Lpo.permute_refl α).symm (Lpo.permute_monotone hle₀ hext)

/-- Suprema of directed families of placed `Lpo`s are placed. -/
lemma Placed.dSup {l : Type} [DCPO l] [OrderBot l] {d : DSet (Lpo l)}
    (h : ∀ α ∈ d, Placed α) : Placed d.dSup := by
  intro x hx
  have hx' : x ∈ ⋃ α ∈ d.carrier, α.nodes := hx
  simp only [Set.mem_iUnion, exists_prop] at hx'
  obtain ⟨α, hα, hxα⟩ := hx'
  rw [← lev_isotone (DSet.le_dSup hα) hxα]
  exact h α hα x hxα

end Lpo
