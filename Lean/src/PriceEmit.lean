import PricePayOne
import ScalarFrameTreeSupply

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut}
  {P : Prism v.resPrime E} {b : Budget v.resPrime} {T : Jets.Frame L.series P b}
  {β γ α : Type} [Fintype β] [Fintype γ] [Fintype α] {m : ℕ} [NeZero m]
  {H d : ℝ}

theorem get_rows (hd : 0 ≤ d) (C : α → β → 𝓞 E) (δ : α → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    {x : β → W.Val (fun _ => 𝓞 E)} (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hy : ∀ j, W.HasTapMod c (d+δ j) 0 (fun i w => ∑ k, C j k * x k i w)) (m : ℕ) [NeZero m] :
    Gets W c d (tapRows c.J m univ C δ) (reduceTuple m W x) := by
  refine gets_all (basal hx m) fun j _ => ?_
  rw [gets_pull hd (basal hx _),Gets,raw_tap (hδ j),Probe.shift_tap,add_comm,← up_add]
  have he (i w) : (modForm m (C j)).toAddMonoidHom (reduceTuple m W x i w) =
      modO m (∑ k, C j k * x k i w) := by
    change (∑ k, modO m (C j k) * modO m (x k i w)) = _
    simp only [map_sum,map_mul]
  simp_rw [he]
  exact (hy j).send_exact (fun _ => (modO m).toAddMonoidHom)

variable [Profiles] [IsGalois ℚ E] {r : ℕ} {D : Band} {X t : ℝ}

omit [IsGalois ℚ E] in
theorem get_emit (h : Ready T) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hB : D.hi * (d+H) ≤ b.energy) {j : Branch E r} (hs : j.1.val ≤ b.shifts)
    {q : ℕ} (hq : 2*q ≤ b.n)
    {x : W.Val (fun _ => 𝓞 E)} (hx : W.HasTapMod c d 0 x)
    {A : Band} (he : Emits L W j.2⁻¹ c.J A q (d+H) x)
    (hw : ∀ a ∈ D, freq v κ j.1.val * a ∈ A) :
    Gets W c d (T.jet c.J (realSlot v j) q (Strip.rect b D H)) (T.push W x) := by
  have h₀ : Gets W c d ⊥ (T.push W x) :=
    gets_bot.mpr (hx.send_exact fun i => (T.global i).toAddMonoidHom)
  let g := Strip.rect b D (d+H)
  have flat : g.Flat D (d+H) := Strip.rect_flat (add_nonneg hd hH) hB
  have wants : g.Wants (freq v κ j.1.val) A (d+H) :=
    ⟨flat.ceil,fun a _ ha => flat.onBand fun hmem => ha (hw a hmem)⟩
  have h₁ := he.has h hs (add_nonneg hd hH) hq wants
  have hf : W.Supplies c (T.jet c.J (realSlot v j) q g) (T.push W x) := by
    have hb := World.has_res (x:=T.push W x)
      (P:=(T.jet c.J (realSlot v j) q g).raw.focus c.I 0) c.le
    rw [Probe.res_focus _ _ c.le] at hb
    exact (hb.mp h₁).2
  refine (gets_cool hd h₀ hf).mono ?_
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc⟩ := (Strip.le_rect (b:=b) (D:=D) hH).mp le_rfl
  refine T.jet_mono _ _ _ (ho.le fun a ha => (hc a (D.mem_pos ha)).trans ?_)
  rw [g.cool_apply hd,flat.of_mem ha,add_sub_cancel_left]
  exact le_max_right ..

theorem get_register (h : Ready T) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hB : D.hi * (d+H) ≤ b.energy) (hr : r ≤ b.shifts)
    (V : α → Actual E) (a : α → γ)
    {x : γ ⊕ β → W.Val (fun _ => 𝓞 E)} (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hj : ∀ i j, 2*marks v r X t (V i) j ≤ b.n)
    (he : ∀ i j, 0 < marks v r X t (V i) j → ∃ A : Band,
      Emits L W j.2⁻¹ c.J A (marks v r X t (V i) j) (d+H) (x (.inl (a i))) ∧
      ∀ y ∈ D, freq v κ j.1.val * y ∈ A) :
    Gets W c d (actualRegister v T c.J V r X t (sources v (b:=b) a β) D H)
      (reduceTuple (v.resPrime.val ^ b.n) W x) := by
  rw [actualRegister,register,pull_finset_sup]
  refine gets_all (basal hx _) fun i _ => ?_
  rw [pull_pull,pull_pull,gets_pull hd (basal hx _)]
  let y := x (.inl (a i))
  change Gets W c d (assembled T c.J _ _ _ _) (T.push W y)
  have h₀ : Gets W c d ⊥ (T.push W y) :=
    gets_bot.mpr ((hx _).send_exact fun i => (T.global i).toAddMonoidHom)
  refine gets_all h₀ fun j hmem => ?_
  obtain ⟨A,hm,hw⟩ := he i j (mem_filter.mp hmem).2
  exact get_emit h hd hH hB (Nat.le_trans (Nat.le_of_lt_succ j.1.isLt) hr) (hj i j)
    (hx _) hm hw
end
end Erdos137.Price
#print axioms Erdos137.Price.get_rows
#print axioms Erdos137.Price.get_register
