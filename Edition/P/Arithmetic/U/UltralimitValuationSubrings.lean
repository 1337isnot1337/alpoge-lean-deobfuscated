/- Reading edition
P.M63420 · Finitely many valuation rings suffice

The limit of an ultrafilter U on the valuation subrings of K consists of the x with
{W : x ∈ W} in U, that is, the x lying in U-almost every W (source lines 8–18). It is a ring
because two sets of U have their intersection in U. It is a valuation ring because U
contains {W : x ∈ W} or its complement, and every W without x contains x⁻¹ (lines 15–18).

The finiteness statement (lines 23–46). Let A be a subset of K. Each valuation ring W is
given a finite set s(W), with s(W) ⊆ W whenever A ⊆ W. The claim is that finitely many
W ⊇ A can be chosen so that every valuation ring W' ⊇ A contains s(W) for one of them.

Suppose not. For W ⊇ A let F(W) be the set of W' ⊇ A that do not contain s(W). Any finitely
many of these sets have a common element (lines 31–36), so some ultrafilter U contains all
of them (lines 37–38). Let L be its limit. Almost every W' contains A, so A ⊆ L (line 39)
and s(L) ⊆ L. For each x in s(L), almost every W' contains x. Since s(L) is finite, almost
every W' contains all of s(L) (lines 40–44). But F(L) is also in U, and no member of F(L)
contains s(L). This contradiction proves the claim (lines 45–46).

P.M71848 pairs this statement with the extension theorem. P.M04015 uses it to replace
exponents that depend on W by a single one, the largest over the finite set.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension

variable {K : Type} [Field K]

def ultrafilterLimit3 (U : Ultrafilter (ValuationSubring K)) : ValuationSubring K where
  carrier := {x | {W : ValuationSubring K | x ∈ W} ∈ U}
  zero_mem' := Filter.univ_mem' fun W => W.zero_mem
  one_mem' := Filter.univ_mem' fun W => W.one_mem
  add_mem' {x y} hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun W h => W.add_mem _ _ h.1 h.2
  mul_mem' {x y} hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun W h => W.mul_mem _ _ h.1 h.2
  neg_mem' {x} hx := Filter.mem_of_superset hx fun W h => W.neg_mem _ h
  mem_or_inv_mem' x := by
    rcases U.mem_or_compl_mem {W : ValuationSubring K | x ∈ W} with h | h
    · exact .inl h
    · exact .inr (Filter.mem_of_superset h fun W hW => (W.mem_or_inv_mem x).resolve_left hW)

theorem mem_ultrafilter_limit_iff {U : Ultrafilter (ValuationSubring K)} {x : K} :
    x ∈ ultrafilterLimit3 U ↔ {W : ValuationSubring K | x ∈ W} ∈ U := Iff.rfl

theorem exists_finite_valuation_subcover (A : Set K) (s : ValuationSubring K → Finset K)
    (hs : ∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) : ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K) := by
  by_contra c
  push Not at c
  obtain ⟨W₀, hW0Prop, -⟩ := c ∅ (by simp)
  set X : Set (ValuationSubring K) := {W | A ⊆ W}
  set F : ValuationSubring K → Set (ValuationSubring K) := fun W => {W' | A ⊆ W' ∧ ¬ ↑(s W) ⊆ (W' : Set K)}
  have hGenerateNeBot : (Filter.generate (F '' X)).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht tfin
    obtain ⟨T, hT, fin, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, ht, tfin, rfl⟩
    obtain ⟨W', h1, h2⟩ := c fin.toFinset (fun W h => hT (fin.mem_toFinset.1 h))
    exact ⟨W', Set.mem_sInter.2 fun _ ⟨W, hW, e⟩ => e ▸ ⟨h1, h2 W (fin.mem_toFinset.2 hW)⟩⟩
  set U := @Ultrafilter.of _ _ hGenerateNeBot
  have mF : ∀ W ∈ X, F W ∈ U := fun W h => Ultrafilter.of_le _ (Filter.mem_generate_of_mem ⟨W, h, rfl⟩)
  have hA : A ⊆ ultrafilterLimit3 U := fun a ha => Filter.mem_of_superset (mF W₀ hW0Prop) fun W h => h.1 ha
  have all : {W : ValuationSubring K | ↑(s (ultrafilterLimit3 U)) ⊆ (W : Set K)} ∈ U := by
    have : {W : ValuationSubring K | ↑(s (ultrafilterLimit3 U)) ⊆ (W : Set K)} =
        ⋂ x ∈ s (ultrafilterLimit3 U), {W : ValuationSubring K | x ∈ W} := by ext W; simp [Set.subset_def]
    rw [this]
    exact (Filter.biInter_finset_mem _).2 fun x hx => hs _ hA hx
  have := Filter.inter_mem all (mF _ hA)
  exact U.empty_notMem (Filter.mem_of_superset this fun W h => h.2.2 h.1)

end ArithmeticCore.Pipeline.ValuationExtension
