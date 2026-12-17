import UpPaid
import UpUniformEdge

namespace Erdos137.Up
open OAI.NumberTheory.Beal Cone WindowPrice NumberField Finset Erdos137.Price
open Erdos137.Relative.Joint
open scoped Classical BigOperators
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  {M X Z : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {I : Type} [Fintype I] (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {J : Type} [Fintype J] [Nonempty J] {κ ω₀ : ℝ} (hk : 0 < κ)
  {b : ℕ} (hb : 0 < b)
  {S : Type} [Finite S] [Nonempty S] {a : Env S}

variable {ω : MarkIndex J I X Z → ℝ} (C : ∀ i, Current E a b (ω i))
  (H : ℝ) {Y : J → I → Parts X Z → ℝ}
  (hy : ∀ j i l, 0 ≤ Y j i l) (p : Padding) (rest : Test E a)


def rowCount (I : Type) [Fintype I] (X Z : ℕ) := (Fintype.card I:ℝ)*Fintype.card (Parts X Z)

omit [Nonempty S] in
theorem rest_small {d R s T : ℝ} (hw : 0 < ω₀) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hω : ∀ x, ω x ≤ 2*ω₀) (hdev : ∀ x, |ω x - ω₀| ≤ s*ω₀)
    (hr : ∀ x, (C x).square ≤ (Y x.1 x.2.1 x.2.2)^2)
    (hR : ∀ j i l, Real.log (1+(Y j i l)^2*b)/2 ≤ R)
    (he : ∀ i l (hi : live A.m (fun i => (D i).V l) i),
       edges (A.m.pieces ((D i).V l) hi (portion_pos l)) p R ≤ d)
    (ht : ∀ x, |nowRate hζ V U fee D A hk Y x| ≤ T) :
    let G := nowPlan hζ V U fee D A C H p rest hk hb hy
    let scale := (Fintype.card J:ℝ)*b*ω₀
    κ * G.rest.fee + imbalance b ω₀ ω (nowRate hζ V U fee D A hk Y) ≤
      κ * rest.fee + rowCount I X Z * (2*d+s*T) * scale := by
  intro G scale
  have h₁ := pool_rest A.m (cells hζ V fee D) factor factor_pos hk hb C H
    (Y:=fun x => Y x.1 x.2.1 x.2.2) (fun _ => hy _ _ _) p rest hd
    (by positivity : 0 ≤ 2*ω₀) hω hr (fun _ => hR _ _ _) (fun x h => he x.2.1 x.2.2 h)
  have h₂ := imbalance_le b ω₀ ω (nowRate hζ V U fee D A hk Y) (by positivity)
    (mul_nonneg hs hw.le) hdev ht
  apply (add_le_add h₁ h₂).trans_eq
  simp only [MarkIndex,Fintype.card_prod,Nat.cast_mul,rowCount,scale]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.rest_small
