import UpJetMarkTiles
namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open Erdos137.Up Real
open scoped Classical BigOperators
noncomputable section
variable {K ι Q P : Type} [Field K] [NumberField K]
  {S : ι → Sector} {t : ℝ} {n G : ℕ} {p : Q → P → Fin n → ι}


open Erdos137.Up.Calendar
variable {x y : ℝ} {v : FinPlace K} {ix : ι → Type} [∀ j, Fintype (ix j)]
    (s : ∀ j, Step v (ix j)) (he : v.e = 1) (hf : v.f = 1)
    (unit : v.abv (discr K) = 1)
    (factor : P → 𝓞 K) (common : ∀ q l i, factor l = (s (p q l i)).factor)
    {N : (j : ι) → ix j → ℕ}
    (D : (j : ι) → (i : ix j) → Fin (N j i) → Band)
    (cover : ∀ j i, ∀ r : ℝ, 0 < r → ∃ (k : Fin (N j i)) (m : ℤ),
      (v.resPrime.val:ℝ)^m*r ∈ padded G (D j i k))
    (ht : 0 < t) (hs : log t + eps G ≤ (G:ℝ)/2)
    (hp : 1 ≤ log v.resPrime.val)
    (high : ∀ j i k, log (D j i k).hi ≤ y+(G:ℝ)/2)

theorem phase_top (d : Band) (ht : 0 < t) (hs : log t + eps G ≤ (G:ℝ)/2)
    (hp : 1 ≤ log v.resPrime.val) (high : log d.hi ≤ y+(G:ℝ)/2) :
    t * (padded G d).hi ≤ exp (y+G) * log v.resPrime.val := by
  refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le hp)
  apply (Real.log_le_log_iff (mul_pos ht (padded G d).hi_pos) (exp_pos _)).mp
  rw [log_mul ht.ne' (padded G d).hi_pos.ne',(padded_log G d).2,Band.len_eq,log_exp]
  linarith only [hs,high]

/-- Uncut pass from the joint row and a simultaneous period certificate.
The scale exp(y+G) uses only the highest cell of the group. -/
def phasePass : Pass K ι p t where
  v := v
  ix := ix
  s := s
  κ := exp (y+G)
  pos := exp_pos _
  unit := unit
  m := factor
  common := common
  tiles := { e := he, f := hf, n := N, B := fun j i k => padded G (D j i k),
             cover := cover,
             low := fun j i k => phase_top _ ht hs hp (high j i k) }

set_option quotPrecheck false
local notation "v₀" => phasePass s he hf unit factor common D cover ht hs hp high
local notation "v₁" => (v₀).splice G D (fun _ _ _ => rfl) ht.le

theorem phasePass_fits
    (hbudget : ∀ j i, (∑ k, (padded G (D j i k)).len) ≤
        log v.resPrime.val + (N j i:ℝ)*(3*eps G)) :
    FitsPeriod (v₁).s (v₁).tiles (eps G) :=
  (v₀).splice_fits G D _ _ (eps_pos G).le hbudget

theorem phasePass_high : log (v₁).κ = y + G := Real.log_exp _

theorem phasePass_low
    (hlo : ∀ j i k, x-(G:ℝ)/2 + eps G ≤ log (D j i k).lo) :
    ∀ j i k, x-(G:ℝ)/2 ≤ log ((v₁).tiles.B j i k).lo := by
  intro j i k
  let a := finProdFinEquiv.symm (show Fin (N j i * 3) from k)
  have h := (Band.le_iff.mp (slice3_le G (D j i a.1) a.2)).1
  refine le_trans ?_ (log_le_log (padded G (D j i a.1)).pos h)
  rw [(padded_log G _).1]
  linarith only [hlo j i a.1]

theorem phasePass_offer (j : ι) (i : ix j) (k : Fin (N j i)) (z : Fin 3) :
    (v₁).offers j ((s j).g i) (slice3 G (D j i k) z) :=
  (v₀).splice_offers G D _ _ j i k z

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms phasePass_fits
#print axioms phasePass_high
#print axioms phasePass_low
#print axioms phasePass_offer
