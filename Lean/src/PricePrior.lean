import PricePrefixGrid
import PricePrefixRead

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets WindowPrice Real Finset
open scoped Classical
noncomputable section
attribute [local instance] Erdos137.Relative.Joint.allProfiles
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {v : FinPlace E} {κ : ℝ} (I : Sector) (x : X → 𝓞 E)
  {N k : ℕ} [NeZero N] {t : ℝ} {α : Type} {S : Finset α}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L.series P b)

theorem incremental (Y : Test E (Env.atom I X)) (g : α → Strip b)
    (J : α → BProbe L.series I T.X)
    (hJ : ∀ i ∈ S, J i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j))
    (hs : (S.sup g).Simple) (hc : ∀ i ∈ S, (J i).Ceil t) (ht : 0 ≤ t)
    (hk : k ≤ b.n) (hn : v.resPrime.val^k ∣ N)
    (hy : ∀ i ∈ S, (J i).read (fun l a => T.global l (x a)) ≤ Y.read L) :
    ((Y + tapPrefix I t x N).read L).UB (Y.read L)
      (Asymptotic.const L.U (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, T.C.loss (↑(v.resPrime.val^k:ℕ)) (J i)))) := by
  let R := N * v.resPrime.val^b.n
  let : NeZero R := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero _ v.resPrime.prop.ne_zero)⟩
  have hN : N ∣ R := dvd_mul_right .. 
  have hR : v.resPrime.val^b.n ∣ R := dvd_mul_left ..
  let B := (tap t : BProbe L.series I (fun _ => ModO E N)).pull (down hN)
  let C := ((S.sup J).pull T.lit).pull (down hR)
  let y := fun (_ : L.ι) (a : X) => modO R (x a)
  have hr : (C.read y) ≤ Y.read L := by
    simp only [C,read_pull,y,down_modO,read_finset_sup]
    exact Finset.sup_le hy
  have ht' : B.read y = (tapPrefix I t x N).read L := by
    rw [prefix_read I t x N ht]
    simp only [B,y,read_pull,down_modO]
  have hu : (B.read y).UB (C.read y) (scale L.U I (B.defect C)) := by
    rw [scale_defect]
    exact Probe.read_ub atom_typed ..
  have hp := prefix_grid T I g J hJ hd hs hc ht hk hn hN hR
  have hu' := (hu.weaken ((scale_le L.U I).mpr hp)).sup_left (Y.read L)
  rw [sup_eq_left.mpr hr,ht',← Test.read_add] at hu'
  exact hu'

variable [IsGalois ℚ E] {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem warm_grid_ub (L : ScaledModel v κ) (hP : P.Lifts) (hk : 0 < κ)
    (W : Band) (hw : W.hi ≤ v.resPrime.val * W.lo)
    (D : α → Band) (Z : α → Finset (Branch E d))
    (hu : ∀ i ∈ S, D i ≤ W)
    (hd : (S : Set α).Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j))
    (ht : 0 ≤ t) (hn : v.resPrime.val^k ∣ N)
    (hh : ∀ i ∈ S, pairs P (Z i) (realSlot v) (fun _ => 1) +
      prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k ≤ (D i).lo * t)
    (Y : Test E (Env.atom I X)) (hy : ∀ i ∈ S, firstWindows I (D i) t x (Z i) v hk ≤ Y) :
    ((Y + tapPrefix I t x N).read L).UB (Y.read L) (Asymptotic.const L.U (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, (D i).width * prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k))) := by
  obtain ⟨e,he⟩ := (S.finite_toSet.image (fun i => (D i).hi*t)).bddAbove
  obtain ⟨b,T,h,he',hs,hn'⟩ := available (Erdos364.Relative.available_fixed v P hP) L hk e d (max 2 k)
  let g (i : α) := Strip.rect b (D i) t
  let J (i : α) := assembled T I (Z i) (realSlot v) (fun _ => 1) (g i)
  have hfl (i) (hi : i ∈ S) : (g i).Flat (D i) t :=
    Strip.rect_flat ht ((he (Set.mem_image_of_mem _ hi)).trans he')
  have hsep : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j) :=
    fun i hi j hj hne => (hfl i hi).onBand.disjoint (hfl j hj).onBand (hd hi hj hne)
  have hle (i) (_ : i ∈ S) : J i ≤ T.F I (g i) :=
    assembled_le T I (Z i) (realSlot v) (fun _ => 1) (g i)
  have hsimp : (S.sup g).Simple := by
    have he : S.sup g ≤ Strip.rect b W t :=
      Finset.sup_le fun i hi => (Strip.le_rect ht).mpr
        ⟨(hfl i hi).onBand.mono (hu i hi),(hfl i hi).ceil⟩
    exact ((Strip.le_rect ht).mp he).1.simple hw
  have hc (i) (hi : i ∈ S) : (J i).Ceil t :=
    (T.ceil_F I (g i) (hfl i hi).ceil).of_le (hle i hi)
  have hy' (i) (hi : i ∈ S) : (J i).read (fun l a => T.global l (x a)) ≤ Y.read L := by
    refine (firstWindows_ge hk I (D i) t x (Z i) h hs (hfl i hi)).trans ?_
    obtain ⟨A,rfl⟩ := exists_add_of_le (hy i hi)
    rw [Test.read_add]
    exact le_sup_left
  have eq (i) (hi : i ∈ S) : T.C.loss (↑(v.resPrime.val^k:ℕ)) (J i) =
      (D i).width * prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k := by
    let a : P.R := ↑(v.resPrime.val^k:ℕ)
    have hv (s : Branch E d) (_ : s ∈ Z i) : P.ev (realSlot v s) a ≠ 0 := by
      unfold a
      rw [map_natCast,Nat.cast_pow]
      exact pow_ne_zero _ (by exact_mod_cast v.resPrime.prop.ne_zero)
    have hsh (s : Branch E d) (_ : s ∈ Z i) : (realSlot v s).1 ≤ b.shifts :=
      (Nat.le_of_lt_succ s.1.isLt).trans hs
    have hsz (s : Branch E d) (_ : s ∈ Z i) : 2*(fun _ : Branch E d => 1) s ≤ b.n :=
      (le_max_left _ _).trans hn'
    have hg : (g i).High (D i) (pairs P (Z i) (realSlot v) (fun _ => 1) +
        prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k) := by
      refine ⟨(hfl i hi).onBand,fun r hr => ?_⟩
      rw [(hfl i hi).of_mem hr]
      exact (hh i hi).trans (mul_le_mul_of_nonneg_right hr.1 ht)
    rw [← toll_power P] at hg ⊢
    exact loss_high T I hsh hsz (fun _ _ => one_pos) (pairs_pos ..)
      (fun _ => assembled_cap T I hsh hsz (fun _ _ => one_pos) (realSlot_inj v).injOn) hv hg
  have hr := incremental I x T Y g J hle hsep hsimp hc ht ((le_max_right _ _).trans hn') hn hy'
  rw [sum_congr rfl eq] at hr
  exact hr

set_option maxHeartbeats 1000000 in
theorem warm_grid (A : WindowPrice.System E) (hP : P.Lifts) (hk : 0 < κ)
    (W : Band) (hw : W.hi ≤ v.resPrime.val * W.lo)
    (D : α → Band) (Z : α → Finset (Branch E d))
    (hu : ∀ i ∈ S, D i ≤ W)
    (hd : (S : Set α).Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j))
    (ht : 0 ≤ t) (hn : v.resPrime.val^k ∣ N)
    (hh : ∀ i ∈ S, pairs P (Z i) (realSlot v) (fun _ => 1) +
      prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k ≤ (D i).lo * t)
    (Y : Test E (Env.atom I X)) (hy : ∀ i ∈ S, firstWindows I (D i) t x (Z i) v hk ≤ Y) :
    (A.W v κ).cost (Y + tapPrefix I t x N) ≤
      (A.W v κ).cost Y + I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, (D i).width * prefixRate v.resPrime (Z i) (realSlot v) (fun _ => 1) k) := by
  exact (A.W_transfer v hk).cost_le_of_ub fun L =>
    warm_grid_ub I x L hP hk W hw D Z hu hd ht hn hh Y hy

end
end Erdos137.Price
#print axioms Erdos137.Price.warm_grid
