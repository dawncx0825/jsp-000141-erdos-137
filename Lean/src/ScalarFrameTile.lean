import OAI.NumberTheory.Beal.JetBounds.Sweep
import PriceSpan

/- Higher multiplicities for the unramified tile in the cold sweep.
Based on OpenAI math d8a83e95, OAI/NumberTheory/Beal/JetBounds/{Jet,Tile}.lean,
Apache 2.0. The only restrictions here are imposed by the frame precision. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {m j : ℕ} {g : Strip b}

theorem block_kernel (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    T.block I m j g = T.C.ker (P.xi m ^ j) (T.F I g) :=
  ((T.full I hm g).ker_pow hj).symm

theorem block_capacity (hm : m ≤ b.shifts) (hj : j ≤ b.n) (g : Strip b) :
    (T.block I m j g).cap = j * (Module.finrank ℚ K * g.area) := by
  rw [block_kernel T I hm hj,Coeff.cap_ker,(T.full I hm g).loss_pow_eq hj,T.loss_xi I hm]

theorem high_tile (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (block_capacity T I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hj) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull,T.lit_block I hd hf hl hj,read_pull,funext e,cost_read_id,
    cap_tap_prime K p j hf.1,block_capacity T I hm hj,hf.area,hd.len]

end
end Erdos137.Scalar.Frame.Cold
