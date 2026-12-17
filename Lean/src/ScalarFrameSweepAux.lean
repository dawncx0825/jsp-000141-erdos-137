import ScalarFrameSweep
import ScalarFrameProject

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Z Y : Type} [Finite Z] [AddCommGroup Z] [Finite Y] [Nonempty Y] {I : Sector}
  {d : ℝ}

theorem raise_join (R S : Read L (fun _ => Env.atom I Y)) (hd : 0 ≤ d) :
    (R ⊔ S).raise d = R.raise d ⊔ S.raise d := by
  refine Read.ext fun W z _ => ?_
  rw [World.sees_raise hd,World.sees_sup,World.sees_sup,
    World.sees_raise hd,World.sees_raise hd]

theorem read_second (Q : BProbe L I (fun _ => Z)) :
    ((Q.read (fun _ => id)).comap (fun _ => Prod.snd) :
        Read L (fun _ => Env.atom I (Y × Z))) = Q.read (fun _ => Prod.snd) :=
  Read.comap_read (g:=fun _ => id) (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) atom_typed Q.raw

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {m j : ℕ} {g : Strip b}

theorem priced_aux (hm : m ≤ b.shifts) (hj : j ≤ b.n)
    (y : ModO K (p.val^j) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (Q : BProbe L I (fun _ => Z)) (hd : 0 ≤ d)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A.cool d ≤ T.block I m j g) :
    let base : Read L (fun _ => Env.atom I (ModO K (p.val^j) × Z)) :=
      Read.tap (up d) (fun _ => id)
    (base ⊔ (A.pull T.lit).read (fun _ x => modO _ (y x)) ⊔
      Q.read (fun _ => Prod.snd)).cost =
      base.cost + scale u I ((A.cool d).cap + (Q.cool d).cap) := by
  dsimp only
  have h := high_with_aux T I hm hj y hy ((Q.cool d).read (fun _ => id)) hs ha
  rw [read_second,cost_read_id,← cool_pull,sub_eq_iff_eq_add,← map_add] at h
  rw [← h,add_comm,← Read.cost_raise _ hd,raise_join _ _ hd,
    raise_cool _ _ hd,raise_cool _ _ hd]
  congr 1
  exact le_antisymm
    (sup_le le_sup_left (le_sup_right.trans le_sup_right))
    (sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right))

variable {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α : Type} (S : Finset α) (σ : α → K →+* ℂ_[p]) (D : α → Band)
  (N : ℕ) (t : α → ℕ → ℝ)
variable (hN : 2*N ≤ b.n) (hD : ∀ i ∈ S, D i ≤ B)
  (ht : ∀ i ∈ S, ∀ j < N, 0 ≤ t i j ∧ t i j ≤ H)
  (hu : ‖(discr K : ℂ_[p])‖ = 1)
  (hd : (S : Set α).Pairwise fun i k => σ i = σ k →
    Disjoint (D i : Set ℝ) (D k : Set ℝ))


include hN ht hD hu hd in
theorem sweep_aux (hn : 1 ≤ N) (hd₀ : 0 ≤ d)
    (y : ModO K (p.val^N) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (Q : BProbe L I (fun _ => Z)) :
    let base : Read L (fun _ => Env.atom I (ModO K (p.val^N) × Z)) :=
      Read.tap (up d) (fun _ => id)
    let q := (allLayers T I C S σ D N t).pull T.lit
    base.cost + scale u I (income S D N t d + (Q.cool d).cap) ≤
      (base ⊔ q.read (fun _ x => modO _ (y x)) ⊔
        Q.read (fun _ => Prod.snd)).cost := by
  dsimp only
  rw [priced_aux T I (Nat.zero_le _) (show N ≤ b.n by omega) y hy Q hd₀ C.full
    (all_top T I C S σ D N t hN hD ht d)]
  exact add_le_add le_rfl ((scale_le u I).mpr
    (add_le_add (stack_lower T I C S σ D N t hN hD ht hu hd hn hd₀) le_rfl))

end
end Erdos137.Scalar.Frame.Cold
