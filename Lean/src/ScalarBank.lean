import ScalarFrameRack


namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section
variable {E U : Type} [Field E] [AddCommGroup U] [Module E U]
  {N d m : ℕ} {S C X : Type}

def bank (fs : List (U →ₗ[E] Space E N)) (h : fs.length = d) :
    U →ₗ[E] (Fin d → Space E N) :=
  (LinearEquiv.funCongrLeft E (Space E N) (finCongr h).symm).toLinearMap.comp (Route.coords fs)

theorem bank_sum (fs : List (U →ₗ[E] Space E N)) (h : fs.length = d) (x : U)
    (e : Energy (Space E N)) :
    ∑ i, e.e (bank fs h x i) = Chain.work e fs x := by
  rw [Route.work_eq]
  exact Equiv.sum_comp (finCongr h).symm (fun i => e.e (Route.coords fs x i))

variable [NumberField E] {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}

def meterEnergy (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) (v : InfinitePlace E) :=
  squaredEnergy (evaluate (n:=2*N) v (normEquiv (B v) (hb v)))

theorem meter_eq (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0)
    (v : InfinitePlace E) (x : Space E N) :
    (meterEnergy (N:=N) B hb v).e x = cost v (B v) x := eval_eq (n:=2*N) v (B v) (hb v) x


end
end Erdos137.Scalar.Frame
