import ScalarFrameBeta

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price Erdos137.Shift
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) (hx : 1 ≤ (X:ℝ))
  {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

set_option maxHeartbeats 3000000 in
include d hw ht hx in
theorem actual_beta (l : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    let o := sequence (hu:=hu) P
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i:E)*rows P l i j)), (∀ i, 0 < z i) →
    beta a.m (Fintype.card (Parts X Z)) o (graphField (rows P l) z B hi)
      (fun σ x => graphOrder (fun i => a.orders i σ x)) =
      budgetB (finrank ℚ E) n (Trace.profile X) (fun j => packet hζ 1 t (U j)) := by
  intro C act n V U J o fee D a z B hi hz
  have hp (σ : Gal(E/ℚ)) (x : ↥a.m.s) :=
    counted d w k t ht σ (zero_lt_one.trans_le (a.m.ge x x.property))
  have hl (x : ↥a.m.s) : x.val < t := (a.m.lt _ x.property).trans_le (a.m.top _ x.property)
  have h₁ (σ : Gal(E/ℚ)) (x : ↥a.m.s) (j : J) :
      (cutVal t σ x (V j):ℝ) = (V j σ).eval x :=
    (hp σ x j).1.trans (ite_eq_left (hl x))
  have h₂ (σ : Gal(E/ℚ)) (x : ↥a.m.s) (j : J) :
      (cutVal t σ x (U j):ℝ) = (U j σ).eval x :=
    (hp σ x j).2.trans (ite_eq_left (hl x))
  funext b
  refine Eq.trans (beta_rows (a:=a) z B hi hz (sequence_injective (hu:=hu) P) h₁ h₂
    (fun σ x => actual_pivots (hu:=hu) d hw ht P l σ (a.m.ge _ x.property)) _
    (total_log d hw ht hx) b) ?_
  cases b <;> rfl

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Price Erdos137.Up Module NumberField Finset
open scoped Classical
noncomputable section
variable {I J E : Type} [Fintype J] [Field E] [NumberField E]
    (n : ℕ)

def blockSize (n : ℕ) : Option J → ℝ
  | none => n+1
  | some _ => 1

def blockLength (s : GraphScale I J) : Option J → ℝ
  | none => s.G
  | some j => s.scalarG j

def purePred (n : ℕ) (e : ℝ) (s : GraphScale I J) (B : Option J → ℝ)
    (b : ℝ) (h : Option J → ℝ) :=
  ∑ i, h i * (blockSize n i*e*b + e*blockLength s i - B i)

theorem pure_pred (e : ℝ) (s : GraphScale I J) (T : Profile) (f : J → Profile)
    {B : Option J → ℝ} (hb : B = budgetB e n T f) (b : ℝ) (h : Option J → ℝ) :
    purePred n e s B b h = predict n e T f s b h := by
  subst B
  refine sum_congr rfl fun i _ => ?_
  cases i <;> simp [blockSize,blockLength,budgetB,blockSlope]

end
end Erdos137.Scalar.Frame

