import GeomOrdinaryCharge
import GeomSeed

/- Algebraic barycentres can be placed in the final affine correction.
   The cold polynomial and its reduction then need no translation. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Routing
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators NNRat

variable {E X J D : Type} [Field E] [NumberField E] [Fintype J] [Fintype D]
  {A : Env X} {N : ℕ} {P : Mux E A J D N} (R : Routing P) (b : ℕ) (i : D)
  (v : InfinitePlace E) (σ : AlgebraicClosure E →+* ℂ)
  (hσ : σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)

def branch (t : P.Term i) : MvPolynomial (R.ports b) (AlgebraicClosure E) :=
  ∏ j ∈ R.path i (R.slot i t), MvPolynomial.X (.inl ⟨i,j⟩)

variable [Fintype X]

def mean (w : Win E A) : E := 𝔼 x, (w.x x : E) / w.d

def expected (P : Mux E A J D N) (b : ℕ) (i : D) (t : P.Term i) : E :=
  (P.win i).d * (if t.2.isSome then (Nat.card (Seed b) : E)⁻¹
    else if t.1 = Fin.last N then 0 else mean (P.win i))

def subtract : MvPolynomial (R.ports b) (AlgebraicClosure E) :=
  -∑ t, branch R b i t * MvPolynomial.C (algebraMap E (AlgebraicClosure E) (expected P b i t))

omit [Fintype J] in
theorem subtract_high (w : R.ports b → ℝ) (M : ℝ)
    (h : ∀ t, M ≤ ∑ j ∈ R.path i (R.slot i t), w (.inl ⟨i,j⟩)) :
    High w M (subtract R b i) := by
  refine High.neg (High.sum fun t _ => High.right _ ?_)
  exact (High.multiplier w (fun j => .inl ⟨i,j⟩) _).weaken (h t)

def centeredValue (P : Mux E A J D N) (b : ℕ) (i : D)
    (σ : AlgebraicClosure E →+* ℂ) (x : P.Assign b) (t : P.Term i) :=
  σ (P.coefficient (algebraMap E (AlgebraicClosure E)) true b i t x) -
  σ (algebraMap E (AlgebraicClosure E) (expected P b i t))

include hσ

omit [Fintype D] [Fintype J] in
theorem sample (x : P.Assign b) (j : Fin N) :
    centeredValue P b i σ x (j.castSucc,none) =
      v.embedding (P.win i).d * Joint.Noise.center
        (fun a => v.embedding (((P.win i).x a : E)/(P.win i).d)) (x.1 (P.page i j)) := by
  have hd : v.embedding ((P.win i).d : E) ≠ 0 :=
    (map_ne_zero _).mpr (fun h => (P.win i).ne (RingOfIntegers.ext h))
  have hm : v.embedding (mean (P.win i)) =
      𝔼 a, v.embedding (((P.win i).x a : E)/(P.win i).d) := by
    simp [mean,expect,NNRat.smul_def]
  have he (a : E) : σ (algebraMap E (AlgebraicClosure E) a) = v.embedding a :=
    DFunLike.congr_fun hσ a
  simp only [map_div₀] at hm
  simp only [centeredValue,coefficient,carrier,ite_true,Fin.lastCases_castSucc,expected,
    Option.isSome_none,Bool.false_eq_true,ite_false,Fin.castSucc_ne_last,he,map_mul,
    Joint.Noise.center,← hm,map_div₀]
  field_simp

omit [Fintype D] [Fintype J] in
theorem noise_sample [Fintype (Seed b)] (x : P.Assign b) (j : Fin (N+1)) (a : P.Piece i) :
    centeredValue P b i σ x (j,some a) =
      v.embedding (P.win i).d * Joint.Noise.center
        (fun y => σ (Seed.value (AlgebraicClosure E) y)) (x.2 ⟨i,j,a⟩) := by
  have he (a : E) : σ (algebraMap E (AlgebraicClosure E) a) = v.embedding a :=
    DFunLike.congr_fun hσ a
  rw [Joint.Noise.seed_center]
  simp only [centeredValue,coefficient,expected,Option.isSome_some,ite_true,he,
    map_mul,map_sub,map_inv₀,map_natCast]
  ring

omit hσ [Fintype D] [Fintype J] in
theorem terminal (x : P.Assign b) :
    centeredValue P b i σ x (Fin.last _,none) = 0 := by
  simp [centeredValue,coefficient,carrier,expected]

omit hσ

def wave (z : R.Vars b → ℂ) (t : P.Term i) :=
  ∏ j ∈ R.path i (R.slot i t), z (R.coord b i j)

def shift (z : R.Vars b → ℂ) :=
  ∑ t, wave R b i z t * σ (algebraMap E (AlgebraicClosure E) (expected P b i t))

theorem translate_eval (T : ℝ) (z : R.Vars b → ℂ) (x : P.Assign b) :
    MvPolynomial.eval₂Hom σ z (R.ordinary T b i x + warp (R.subtract b i)) =
      (∑ t, wave R b i z t * centeredValue P b i σ x t) + z none * R.shift b i σ z := by
  simp only [Routing.ordinary,subtract,warp,branch,shift,wave,centeredValue,
    map_add,map_mul,map_neg,map_sum,map_prod,map_sub,map_one,MvPolynomial.rename_X,
    MvPolynomial.rename_C,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,coord,
    mul_sub,sum_sub_distrib]
  unfold Mux.rig
  dsimp only
  ring

end Erdos137.Relative.Multiplex.Routing
#print axioms Erdos137.Relative.Multiplex.Routing.subtract_high
#print axioms Erdos137.Relative.Multiplex.Routing.sample
#print axioms Erdos137.Relative.Multiplex.Routing.noise_sample
