import ContactReal
import ContactOffset

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar Matrix
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} {B : ShiftedJet P (m,φ) c d x} {A : Along (algebraMap F E) P Q}
  {W : Past Q φ m} [LinearOrder (Branch E φ)] {σ : Branch E φ} {j : ℕ}
  (T : FullTurn B A W σ j)

def FullTurn.minor (n h : ℕ) :=
  layer n h (Q.ev (m,σ.val) T.H.a) T.off
    (Q.ev (m,σ.val) T.M.d / Q.ev (m,σ.val) (A.map B.U))

theorem FullTurn.graded (n h : ℕ) (z : Fin (n+1) → Q.R) (i : Active n h) :
    ∃ r, total n T.H.a T.H.b T.M.c T.M.d (shifted n h (Q.eta (m,σ.val)) z) i.val.val =
      Q.eta (m,σ.val)^h*r ∧
      Q.ev (m,σ.val) r / Q.ev (m,σ.val) (A.map B.U)^(n-i.val.val) =
        ((T.minor n h) *ᵥ (fun l => Q.ev (m,σ.val) (z l.val))) i :=
  graded_row n h (Q.ev (m,σ.val)) _ (Q.ker _) ((Q.ker ..).mp T.H.gone) z i

theorem FullTurn.minor_price (n : ℕ) :
    T.value n = (∑ h ∈ range n, price (T.minor n h).det) -
      ((n:ℝ)+1)*(n/2:ℝ)^2*price (localProduct σ Q m j * Q.ev (m,σ.val) W.factor) -
      index n * B.L := rfl

end
end Erdos137.Relative
#print axioms Erdos137.Relative.FullTurn.graded
#print axioms Erdos137.Relative.FullTurn.minor_price
