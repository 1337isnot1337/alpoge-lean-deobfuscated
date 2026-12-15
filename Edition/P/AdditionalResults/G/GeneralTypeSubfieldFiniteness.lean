/- Reading edition
Formulates finiteness of general-type intermediate fields inside a finitely generated
field extension and finiteness of algebra homomorphisms from a general-type field into
such an extension over an algebraically closed characteristic-zero base.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds

set_option autoImplicit false
namespace UniformBounds2
open GT

def RegularSubfieldCount : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | GeneralType2 k W}.Finite
def FiniteGeneralTypeEmbeddings : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → GeneralType2 k W → Finite (W →ₐ[k] K)

end UniformBounds2
