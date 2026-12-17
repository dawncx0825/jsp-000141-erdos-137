import ScalarFrameTileExtra
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

/- Auxiliary labels may influence the lift of the entire p-primary
tile. The first projection only has to agree modulo p^j. The atomic
product argument follows OpenAI math d8a83e95, Bose/Recovery.lean. -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {Y Z : Type} [Finite Y] [AddCommGroup Y] [Finite Z] [Nonempty Z]
    {I : Sector}

theorem project_cost (A : BProbe L I (fun _ => Y)) (R : Read L (fun _ => Env.atom I Z)) :
    (A.read (fun _ => Prod.fst) ⊔ R.comap (fun _ => Prod.snd) :
      Read L (fun _ => Env.atom I (Y × Z))).cost =
      scale u I A.cap + R.cost := by
  have he : (fun _ : ι => Env.atom I (Y × Z)) =
      fun _ => (Env.atom I Y).prod (Env.atom I Z) := by
    funext i
    ext J x y
    simp [Prod.ext_iff,imp_and]
  have hfst : ∀ᶠ _ : ι in u, (Env.atom I (Y × Z)).Local (Env.atom I Y) Prod.fst :=
    .of_forall fun _ => Env.local_atom.mpr Env.typed_atom
  have h : A.read (fun _ => Prod.fst) =
      ((A.read (fun _ => id)).comap (fun _ => Prod.fst) :
        Read L (fun _ => Env.atom I (Y × Z))) :=
    (Read.comap_read (g:=fun _ => id) hfst atom_typed A.raw).symm
  rw [h,he,← cost_read_id]
  exact Read.cost_prod _ _

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
  {m j : ℕ} {g : Strip b}

theorem high_with_aux (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val^j) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (R : Read L (fun _ => Env.atom I Z))
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x)) ⊔
      R.comap (fun _ => Prod.snd)).cost - R.cost = scale u I A.cap := by
  have hR := project_cost (Y:=ModO K (p.val^j)) ⊥ R
  simp only [read_bot,bot_sup_eq,cap_bot,map_zero,zero_add] at hR
  rw [read_pull,← hR]
  refine extra_eq _ _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine extra_sat _ _ curved (j * Module.finrank ℚ K)
    (fun f => (block_capacity T I hm hj f).trans (mul_assoc ..).symm)
    (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val hj) i (modO _ (y x))) = Prod.fst :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull,T.lit_block I hd hf hl hj,read_pull,funext e,project_cost,hR,
    add_sub_cancel_right,cap_tap_prime K p j hf.1,block_capacity T I hm hj,hf.area,hd.len]

end
end Erdos137.Scalar.Frame.Cold
