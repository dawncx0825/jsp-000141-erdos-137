import GeomCascadeToll

/- Transfer a list of perturbed readings through a cascade. The
   hypotheses about supplying input readings are inequalities of
   actual probes, independently of the scalar estimates on the gaps. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter MeasureTheory Asymptotic Finset Sensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]

theorem sequence (R : ℕ → Read L.series A) (e : ℕ → Asymptotic L.U)
    (step : ∀ j < n, (R j).UB (R (j+1)) (e j)) :
    (R 0).UB (R n) (∑ j ∈ range n, e j) := by
  induction n with
  | zero => simpa using Read.ub_refl (R 0)
  | succ m ih =>
    rw [sum_range_succ]
    exact (ih (fun j hj => step j (by omega))).trans (step m (by omega))

def requests (c : I → Cut) (a : ℝ) (F : I → ℕ → ℝ → ℝ)
    (x : I → ℕ → ∀ k, X k → L.R k) (j : ℕ) : Read L.series A :=
  univ.sup fun i => (L.view (c i) .id a (F i j)).read (x i j)

theorem transmit (R : ℕ → Read L.series A) (c : I → Cut) (a : ℝ)
    (F G : I → ℕ → ℝ → ℝ) (x : I → ℕ → ∀ k, X k → L.R k)
    (hx : ∀ i j, j < n → ∀ᶠ k in L.U, (A k).Typed (c i).I (x i j k))
    (haveG : ∀ j < n, requests c a G x j ≤ R (j+1))
    (raiseF : ∀ j < n, R j ≤ R (j+1) ⊔ requests c a F x j) :
    (R 0).UB (R n) (∑ i, ∑ j ∈ range n, (L.view (c i) .id a (F i j)).defect
      (L.view (c i) .id a (G i j))) := by
  rw [sum_comm]
  apply sequence
  intro j hj
  have h : (requests (A := A) c a F x j).UB (requests c a G x j)
      (∑ i, (L.view (c i) .id a (F i j)).defect (L.view (c i) .id a (G i j))) :=
    Read.ub_finset_sup (fun i _ => Probe.read_ub (hx i j hj) _ _)
  exact (h.sup_left (R (j+1))).mono (raiseF j hj) (sup_le le_rfl (haveG j hj))

theorem transport [L.WindowLaws] [Bose]
    (R : ℕ → Read L.series A) (c : I → Cut) (a : ℝ)
    (F G : I → ℕ → ℝ → ℝ) (x : I → ℕ → ∀ k, X k → L.R k)
    (hx : ∀ i j, j < n → ∀ᶠ k in L.U, (A k).Typed (c i).I (x i j k))
    (haveG : ∀ j < n, requests c a G x j ≤ R (j+1))
    (raiseF : ∀ j < n, R j ≤ R (j+1) ⊔ requests c a F x j)
    (hf : ∀ i j, j < n → Radial a (F i j)) (hg : ∀ i j, j < n → Radial a (G i j))
    (base : I → ℝ → ℝ) (hbase : ∀ i, Radial 0 (base i)) (l δ : I → ℕ → ℝ)
    (hl : ∀ i j, j < n → 0 < l i j) {u B : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ B)
    (hd : ∀ i r, 0 < r → (∑ j ∈ range n, max 0 (F i j r - G i j r)) +
      correction (l i) (δ i) n r ≤ base i r + 2 * budget u B (l i) n r) :
    (R 0).UB (R n)
      (∑ i, (toll L (c i).J (base i) + Asymptotic.const L.U
        (4*n*B*u - (c i).J.mass * (∑ j ∈ range n, δ i j / l i j)))) := by
  refine (transmit R c a F G x hx haveG raiseF).weaken (sum_le_sum fun i _ => ?_)
  rw [add_comm, ← sub_le_iff_le_add]
  exact toll_defect L (c i) (hf i) (hg i) (hbase i) (hl i) hu hb (hd i)

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.transport
