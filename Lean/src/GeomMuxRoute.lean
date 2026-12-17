import GeomEdgeTrial
import OAI.NumberTheory.Beal.Sensor.Formula

/- Use the original OAI mux with a different polynomial presentation.
   A single weight per edge suffices. The formal prefix for the signal
   and every noise on the same slot is identical. This substitution
   is valid in the unperturbed local formula because it quantifies
   over every tuple of the specified valuations. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone WindowPrice Sensor Hermite Finset Real
open scoped Classical BigOperators
variable {K F X J D : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
  {A : Env X} {N : ℕ} (P : Mux K A J D N)

def increment (a : Fin (N+1) → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases (a 0) (fun j => a j.succ - a j.castSucc)

theorem sum_increment (a : Fin (N+1) → ℝ) (j : Fin (N+1)) :
    ∑ i ∈ Iic j, increment a i = a j := by
  induction j using Fin.induction with
  | zero =>
    have h : Iic (0 : Fin (N+1)) = {0} := by ext k; simp
    simp [increment,h]
  | succ j ih =>
    have hp : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have hn : j.succ ∉ Iic j.castSucc := by simp [Fin.le_def]
    rw [hp,sum_insert hn,ih]
    simp [increment]

def baseScore (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (j : Fin (N+1)) :=
  P.floorScore h T i + (P.coeffScore h T i j + β i j)

def edgeScore (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :=
  increment (baseScore P h T β i) t.1

def path (i : D) (t : P.Term i) : Finset (P.Term i) :=
  (Iic t.1).image (fun k => (k,none))

theorem sum_path (h T : ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    ∑ x ∈ path P i t, edgeScore P h T β i x = P.score h T 0 β i t := by
  unfold path
  rw [sum_image (by intro a _ b _ he; exact congrArg Prod.fst he)]
  simp [edgeScore,sum_increment,baseScore,Mux.score]

variable [Fintype J] [Fintype D]

def wired (e : K →+* F) (h T : ℝ) (live : Bool) (b : ℝ) : Wired F (P.Assign b) P.Term where
  toRig := P.rig e h T live b
  path := path P

theorem norm_route {B : Type} [Field B] (v : AbsoluteValue B ℝ)
    (e : K →+* F) (h T : ℝ) (live : Bool) (b u : ℝ)
    (β : D → Fin (N+1) → ℝ) (z : ∀ i, P.Term i → B)
    (hz : ∀ i x, v (z i x) = exp (-(edgeScore P h T β i x / u)))
    (i : D) (t : P.Term i) :
    v ((wired P e h T live b).route z i t) = exp (-(P.score h T 0 β i t / u)) := by
  change v (∏ x ∈ path P i t, z i x) = _
  simp_rw [map_prod,hz,← Real.exp_sum,sum_neg_distrib,← sum_div,sum_path]

end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.norm_route
