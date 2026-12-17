import PricePriorEmit
import PricePriorTyped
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
open Erdos137.Scalar.Frame.Cold
variable [IsGalois ℚ E] {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem prior_multi (hP : P.Lifts) (hk : 0 < κ)
    (W : Band) (hw : W.hi ≤ v.resPrime.val * W.lo)
    (D : α → Band) (m : α → Branch E d → ℕ)
    (hu : ∀ i ∈ S, D i ≤ W)
    (hd : (S : Set α).Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j))
    (ht : 0 ≤ t) (hn : v.resPrime.val^k ∣ N)
    (hh : ∀ i ∈ S, pairs P (activeSet (m i)) (realSlot v) (m i) +
      prefixRate v.resPrime (activeSet (m i)) (realSlot v) (m i) k ≤ (D i).lo * t)
    (Y : Test E A) (hy : ∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ y, W.Sees (Y.read L) y →
      ∀ i ∈ S, ∀ j, 0 < m i j → ∃ B : Band,
      Emits L W j.2⁻¹ I B (m i j) t (fun n w => x (y n w)) ∧
        ∀ a ∈ D i, freq v κ j.1.val * a ∈ B) :
    WarmUB v κ (Y + typedPrefix hx t N) Y (I.mass * (t * log (Nat.card (ModO E N)) -
        ∑ i ∈ S, (D i).width * prefixRate v.resPrime (activeSet (m i)) (realSlot v) (m i) k)) := by
  intro L
  let M := S.sup (fun i => univ.sup (fun j => 2*m i j))
  obtain ⟨e,he⟩ := (S.finite_toSet.image (fun i => (D i).hi*t)).bddAbove
  obtain ⟨b,T,h,he',hs,hn'⟩ := available (Erdos364.Relative.available_fixed v P hP) L hk e d (max M k)
  let g (i : α) := Strip.rect b (D i) t
  let J (i : α) := assembled T I (activeSet (m i)) (realSlot v) (m i) (g i)
  have hfl (i) (hi : i ∈ S) : (g i).Flat (D i) t :=
    Strip.rect_flat ht ((he (Set.mem_image_of_mem _ hi)).trans he')
  have hsep : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j) :=
    fun i hi j hj hne => (hfl i hi).onBand.disjoint (hfl j hj).onBand (hd hi hj hne)
  have hle (i) (_ : i ∈ S) : J i ≤ T.F I (g i) :=
    assembled_le T I (activeSet (m i)) (realSlot v) (m i) (g i)
  have hsimp : (S.sup g).Simple := by
    have he : S.sup g ≤ Strip.rect b W t :=
      Finset.sup_le fun i hi => (Strip.le_rect ht).mpr
        ⟨(hfl i hi).onBand.mono (hu i hi),(hfl i hi).ceil⟩
    exact ((Strip.le_rect ht).mp he).1.simple hw
  have hc (i) (hi : i ∈ S) : (J i).Ceil t :=
    (T.ceil_F I (g i) (hfl i hi).ceil).of_le (hle i hi)
  have hsz (i) (hi : i ∈ S) (s : Branch E d) (_ : s ∈ activeSet (m i)) : 2*m i s ≤ b.n :=
    (le_sup (f:=fun j => 2*m i j) (mem_univ s)).trans
      ((le_sup (f:=fun i => univ.sup (fun j => 2*m i j)) hi).trans ((le_max_left _ _).trans hn'))
  have hy' (i) (hi : i ∈ S) := prior_emit I hx Y (activeSet (m i)) (m i) h hs ht
    (hsz i hi) (hfl i hi) (fun W y hw j hj => hy L W y hw i hi j (mem_filter.mp hj).2)
  have eq (i) (hi : i ∈ S) : T.C.loss (↑(v.resPrime.val^k:ℕ)) (J i) =
      (D i).width * prefixRate v.resPrime (activeSet (m i)) (realSlot v) (m i) k := by
    let a : P.R := ↑(v.resPrime.val^k:ℕ)
    have hv (s : Branch E d) (_ : s ∈ activeSet (m i)) : P.ev (realSlot v s) a ≠ 0 := by
      unfold a
      rw [map_natCast,Nat.cast_pow]
      exact pow_ne_zero _ (by exact_mod_cast v.resPrime.prop.ne_zero)
    have hsh (s : Branch E d) (_ : s ∈ activeSet (m i)) : (realSlot v s).1 ≤ b.shifts :=
      (Nat.le_of_lt_succ s.1.isLt).trans hs
    have hg : (g i).High (D i) (pairs P (activeSet (m i)) (realSlot v) (m i) +
        prefixRate v.resPrime (activeSet (m i)) (realSlot v) (m i) k) := by
      refine ⟨(hfl i hi).onBand,fun r hr => ?_⟩
      rw [(hfl i hi).of_mem hr]
      exact (hh i hi).trans (mul_le_mul_of_nonneg_right hr.1 ht)
    rw [← toll_power P] at hg ⊢
    exact loss_high T I hsh (hsz i hi) (fun _ hx => (mem_filter.mp hx).2) (pairs_pos ..)
      (fun _ => assembled_cap T I hsh (hsz i hi) (fun _ hx => (mem_filter.mp hx).2) (realSlot_inj v).injOn) hv hg
  have hr := typed_incremental hx T Y g J hle hsep hsimp hc ht ((le_max_right _ _).trans hn') hn hy'
  rw [sum_congr rfl eq] at hr
  exact hr

end
end Erdos137.Price
#print axioms Erdos137.Price.prior_multi
