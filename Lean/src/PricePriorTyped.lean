import PriceTyped
import PriceEmit
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice Real Finset
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} {A : Env X} {I : Sector} {x : X → 𝓞 E} (hx : A.Typed I x)
  {N k : ℕ} [NeZero N] {t : ℝ} {α : Type} {S : Finset α}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L.series P b)

include hx in
theorem typed_incremental (Y : Test E A) (g : α → Strip b)
    (J : α → BProbe L.series I T.X)
    (hJ : ∀ i ∈ S, J i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j))
    (hs : (S.sup g).Simple) (hc : ∀ i ∈ S, (J i).Ceil t) (ht : 0 ≤ t)
    (hk : k ≤ b.n) (hn : v.resPrime.val^k ∣ N)
    (hy : ∀ i ∈ S, ((J i).read (fun l (a : Set.range x) => T.global l a.val)).comap (fun _ => Set.rangeFactorization x) ≤ Y.read L) :
    ((Y + typedPrefix hx t N).read L).UB (Y.read L)
      (Asymptotic.const L.U (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, T.C.loss (↑(v.resPrime.val^k:ℕ)) (J i)))) := by
  let R := N * v.resPrime.val^b.n
  let : NeZero R := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ v.resPrime.prop.ne_zero)⟩
  have hN : N ∣ R := dvd_mul_right .. 
  have hR : v.resPrime.val^b.n ∣ R := dvd_mul_left ..
  let B := (tap t : BProbe L.series I (fun _ => ModO E N)).pull (down hN)
  let C := ((S.sup J).pull T.lit).pull (down hR)
  let y := fun (_ : L.ι) (a : Set.range x) => modO R a.val
  have hu : (B.read y).UB (C.read y) (scale L.U I (B.defect C)) := by
    rw [scale_defect]
    exact Probe.read_ub atom_typed ..
  have hp := prefix_grid T I g J hJ hd hs hc ht hk hn hN hR
  have h' := Read.UB.comap (.of_forall fun _ => range_local hx)
    (hu.weaken ((scale_le L.U I).mpr hp))
  have hr : (C.read y).comap (fun _ => Set.rangeFactorization x) ≤ Y.read L := by
    simp only [C,read_pull,y,down_modO,read_finset_sup]
    refine Read.le_iff.mpr fun W z hz => ?_
    have hh (i) (hi : i ∈ S) := (World.sees_comap (.of_forall fun _ => range_local hx)).mp
      (hz.mono (hy i hi))
    refine (World.sees_comap (.of_forall fun _ => range_local hx)).mpr
      ⟨hz.assigns,World.sees_finset_sup.mpr ⟨?_,fun i hi => (hh i hi).2⟩⟩
    exact hz.assigns.map (.of_forall fun _ => range_local hx)
  have ht' : (B.read y).comap (B:=fun _ => A) (fun _ => Set.rangeFactorization x) =
      (typedPrefix hx t N).read L := by
    rw [← prefix_pull hx,Test.read_pull,prefix_read _ _ _ _ ht]
    simp only [B,y,read_pull,down_modO]
  have hu' := h'.sup_left (Y.read L)
  rw [sup_eq_left.mpr hr,ht',← Test.read_add] at hu'
  exact hu'

end
end Erdos137.Price
#print axioms Erdos137.Price.typed_incremental
