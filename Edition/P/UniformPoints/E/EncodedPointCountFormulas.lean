/- Reading edition
Encodes point counting parameters and complex arrays using natural number pairing and
proves that the resulting conditional segment assertion is expressible as a formula.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.Hypersurfaces.C.ComputableBoundsForFormRepresentations
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PointCountEncoding
open Complexes.FirstOrder3
open SmoothHypersurfaces2.Vojta.FormRepresentationCompactness (hNormHeight2 pm)

def decodeBlock (k : ℕ) (t : ℕ → ℂ) (T : Type) [NatCoded T] (i : T) : ℂ := t (k.pair (NatCoded.cd i))
def segmentImplication (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  AdmissibleData2 m (decodeBlock 0 t (Fin C)) (decodeBlock 2 t (Fin N)) (decodeBlock 3 t (Fin s ⊕ Fin r)) (decodeBlock 4 t (Option (Fin r))) →
    PointCountAlternatives R n m (decodeBlock 0 t (Fin C)) (decodeBlock 1 t ℕ) (decodeBlock 2 t (Fin N)) (decodeBlock 3 t (Fin s ⊕ Fin r)) (decodeBlock 4 t (Option (Fin r)))
def heightScale (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  segmentImplication R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem encoded_segment_implication_pair (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : heightScale R (m.pair (C.pair (N.pair (s.pair r)))) = segmentImplication R m C N s r := by
  simp only [heightScale, Nat.unpair_pair]
theorem decode_extended_array (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [NatCoded T] (x : T → ℂ) (h : W k = Function.extend NatCoded.cd x 0) : decodeBlock k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [decodeBlock, Nat.unpair_pair]
    rw [h]
    exact NatCoded.inj.extend_apply x 0 i
theorem decoded_array_definable (K : GaloisBasis) (Γ : EncodedContext) (k : ℕ) (ι : Γ.α → Type) [∀ a, NatCoded (ι a)] : Vec2 Γ fun a => decodeBlock k (Γ.arr a) (ι a) := by
  have i : bigN (Γ.finiteIndex ι) fun z => NatCoded.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := hNormHeight2 (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.termClosure_of_core.2.2.1 (Γ.finiteIndex ι) _ j
  exact a
theorem encoded_segment_is_formula (K : GaloisBasis) (segment_conditions_is_formula : segmentOutputsFirstOrder) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : EncodedContext) {c n : Γ.α → ℕ} (hc : bigN Γ c) (hn : bigN Γ n) : IsFormula Γ fun a => heightScale R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hSndPrimrec : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := hNormHeight2 hSndPrimrec hc
  have c2 := hNormHeight2 hSndPrimrec c1
  have hPrimrec := hNormHeight2 hSndPrimrec c2
  have a := segment_conditions_is_formula Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (hNormHeight2 u1 hc) (hNormHeight2 u1 c1) (hNormHeight2 u1 c2) (hNormHeight2 u1 hPrimrec) (hNormHeight2 hSndPrimrec hPrimrec) (decoded_array_definable K Γ 0 _) (decoded_array_definable K Γ 1 fun _ => ℕ) (decoded_array_definable K Γ 2 _) (decoded_array_definable K Γ 3 _) (decoded_array_definable K Γ 4 _)
  exact a

theorem point_count_encoding_of_inputs (log : Complexes.FirstOrder3.JacobianOrPowerRatioBasis) (closure6 : Complexes.FirstOrder3.GaloisBasis) (computable4 : Complexes.FirstOrder3.UniformComputableBound) (segment_conditions_is_formula : UniformPoints2.segmentOutputsFirstOrder) : UniformPoints2.boundedFromExistence := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := encoded_segment_is_formula closure6 segment_conditions_is_formula kl.1 _ k (closure6.mor ((top L).finiteIndex fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (closure6.bdd ((top L).finiteIndex fun _ => ℕ) (fun _ => Unit) (closure6.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (closure6.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => heightScale R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, segmentImplication R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (decodeBlock 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := computable4 L (fun a M => ∃ b ≤ M, heightScale R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, hW0, hW1, hW2, hW3, hScale⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend NatCoded.cd κ 0 ∧ W 1 = Function.extend NatCoded.cd e 0 ∧ W 2 = Function.extend NatCoded.cd ξ 0 ∧
      W 3 = Function.extend NatCoded.cd η 0 ∧ W 4 = Function.extend NatCoded.cd v 0 :=
    ⟨fun j => [Function.extend NatCoded.cd κ 0, Function.extend NatCoded.cd e 0, Function.extend NatCoded.cd ξ 0, Function.extend NatCoded.cd η 0, Function.extend NatCoded.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : heightScale R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [encoded_segment_implication_pair, segmentImplication, decode_extended_array W 0 κ hW0, decode_extended_array W 1 e hW1, decode_extended_array W 2 ξ hW2, decode_extended_array W 3 η hW3, decode_extended_array W 4 v hScale] at q'
  exact ⟨b, lb, q' hy⟩

end UniformPoints2.PointCountEncoding
