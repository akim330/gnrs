import Proofs.Combinatorics.GNRSStripHandle
import Proofs.Combinatorics.GNRSTilesMarks
import Proofs.Combinatorics.GNRSTilesStrip

/-!
# A second strip between two channels, with its columns

`ThreeCuts.Bridge` forgets which columns the strip uses. Here they are
kept. The gates of the linkage may be scattered over the first channel.
At least half of them lie on one side of the middle column, and only
these are used. So half of the first channel stays free.

The bars of the strip end on the two active wheels, at the stops of the
columns f and g. The columns f are increasing. The columns g decrease if
the strip is compatible with the orders of the two channels, and increase
if it is reversed.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
  {Z K R J S D X Y A T₀ : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k r q : ℕ} {U : Channel P n d} {T : Channel P' n' d'}

theorem clock_zero {o : Fin n} (h : o.val = 0) (x : Fin n) : Bend.clock o x = x.val :=
  ite_eq_left (show o.val ≤ x.val from h ▸ Nat.zero_le _)

/-- Half of a large family of columns lies on one side of the middle. -/
theorem halved (f : Fin k → Fin n) {j : ℕ} (big : 2*j ≤ k) :
    ∃ α : Fin j → Fin k, Injective α ∧
      ((∀ i, (f (α i)).val < n/2) ∨ ∀ i, n/2 ≤ (f (α i)).val) := by
  have choose_from (Q : Fin k → Prop) [DecidablePred Q] (h : j ≤ (Finset.univ.filter Q).card) :
      ∃ α : Fin j → Fin k, Injective α ∧ ∀ i, Q (α i) := by
    obtain ⟨E,sub,card⟩ := Finset.exists_subset_card_eq h
    let e := E.orderIsoOfFin card
    exact ⟨fun i => (e i).val,fun x y h => e.injective (Subtype.ext h),
      fun i => (Finset.mem_filter.mp (sub (e i).property)).2⟩
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => (f i).val < n/2)
  rw [Finset.card_univ,Fintype.card_fin] at total
  by_cases h : j ≤ (Finset.univ.filter fun i => (f i).val < n/2).card
  · obtain ⟨α,i,m⟩ := choose_from _ h
    exact ⟨α,i,.inl m⟩
  obtain ⟨α,i,m⟩ := choose_from (fun i => ¬ (f i).val < n/2) (by omega)
  exact ⟨α,i,.inr fun i => not_lt.mp (m i)⟩

namespace ThreeCuts

/-- The rims of the two active cuts. -/
abbrev rims (U : Channel P n d) (T : Channel P' n' d') (s s' : ℕ) : Set V :=
  nodes (U.wheel s).rim ∪ nodes (T.wheel s').rim

/-- The society left by both active cuts. -/
abbrev common (b : ThreeCuts G Z K R D₀ U a c q) (b' : ThreeCuts G Z J S D₁ T a' c' q) : Set V :=
  b.active.society ∩ b'.active.society

/-- Its graph. -/
abbrev left (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q) : SimpleGraph V :=
  b.active.rest ⊓ b'.active.rest

/-- A strip with k bars between the two active wheels, after deleting
at most w₀ vertices off both closed collars. -/
structure Second (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q) (k w₀ : ℕ) where
  w : ℕ
  f : Fin w → Fin n
  g : Fin w → Fin n'
  rev : Bool
  inc : StrictMono f
  sorted : if rev then StrictAnti g else StrictMono g
  side : (∀ i, (f i).val < n/2) ∨ ∀ i, n/2 ≤ (f i).val
  l : ℕ
  pos : 0 < l
  last : l+k+2 < w
  pin : Bool → ℕ → V
  block : Bool → ℕ → List V
  upper : U.Assigned (a+c) f false (pin true) (block true)
  lower : T.Assigned (a'+c') g rev (pin false) (block false)
  dead : Set V
  small : dead.ncard ≤ w₀
  paid : dead ⊆ b.common b'
  clean : Disjoint dead (b.active.core ∪ b'.active.core)
  keep : Set V
  retain : rims U T (a+c) (a'+c') ⊆ keep
  sub : keep ⊆ b.common b' \ dead
  few : Small (b.left b') (b.common b' \ dead) keep
  box : Corners V
  patch : Set V
  X : List V
  Y : List V
  bar : ℕ → Set V
  ladder : Tiles.Ladder (torso (b.left b') ((b.common b' \ dead) \ keep)) patch (box.box X Y)
    l (l+k+1) pin bar
  inside : patch ⊆ keep
  meet : patch ∩ rims U T (a+c) (a'+c') = box.seams
  exit : ∀ x ∈ patch, ∀ y ∈ keep \ patch,
    (torso (b.left b') ((b.common b' \ dead) \ keep)).Adj x y → x ∈ box.fronts X Y
  atA : box.a = pin true l
  atB : box.b = pin true (l+k+1)
  atC : box.c = pin false (l+k+1)
  atR : box.r = pin false l
  order : ∃ M, 0 < M.length ∧
    Depth.Surface.Same (U.wheel (a+c)).rim (Depth.Strip.two box.a box.U box.b M)
  order' : ∃ N, 0 < N.length ∧
    Depth.Surface.Same (T.wheel (a'+c')).rim (Depth.Strip.two box.c box.O box.r N)

end ThreeCuts

omit [Fintype V] in
/-- Intact bars depend only on the edges of the society. -/
theorem intact_agree {p w h k : ℕ} {R : Set V} {M : Belt G S p w h k} {m : Marks M R}
    {i j : ℕ} {e : Corners V} {W : Set V} {X Y : List V}
    (intact : m.Intact i j e W A T₀ X Y) (u : Agrees G H S) (sub : T₀ ⊆ S) :
    ∀ t, i < t → t < j → Ear.Thread (torso H ((S \ W) \ A)) T₀ (nodes (e.patch X Y))
      (m.pin true t) (m.pin false t) (nodes (m.bar t) ∩ T₀) := by
  intro t it tj
  have s := (intact t it tj).1
  have agree := (u.graph (D := (S \ W) \ A) (Set.sdiff_subset.trans Set.sdiff_subset)).mono sub
  exact ⟨s.sub,s.conn.mono fun x y e => (agree x (s.sub x.2) y (s.sub y.2)).mp e,
    s.left,s.right,s.first,s.last,s.ne,s.ends⟩

omit [Fintype V] in
/-- Read an assignment on a shifted channel in the original one. -/
theorem assigned_shift {e : U.Available H a q} {w : ℕ} {f : Fin w → Fin n} {rev : Bool}
    {pin : ℕ → V} {block : ℕ → List V} (hc : 1 ≤ c) (cq : c ≤ q)
    (h : e.channel.Assigned c f rev pin block) : U.Assigned (a+c) f rev pin block := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [h.eq i,e.channel_stop hc]
  have m := h.full i
  rwa [e.channel_block cq] at m

namespace ThreeCuts
variable {t w p : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}

/-- Many paths between gates of the two channels give a second strip. Its
columns in the first channel lie on one side of the middle column. -/
theorem second_of_linked (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q) (dis : Disjoint K J) (link : b.linked b' f g)
    (room : 6*p+3 ≤ q) (hw : 0 < w) (large : 2*((w-1)*(w-1)+1) ≤ k)
    (wide : guardedWidth p t ≤ w)
    (deep : 1+2*Mesh.jumpCost p+3 ≤ c) (deep' : 1+2*Mesh.jumpCost p+3 ≤ c')
    (no : ¬ Problem.Minor (completeGraph (Fin p)) (b.host ⊓ b'.host)) :
    Nonempty (b.Second b' t (2*Mesh.jumpCost p)) := by
  obtain ⟨e,e'⟩ := b.both b' dis
  obtain ⟨sub,sub'⟩ := b.joint_space b' dis
  obtain ⟨s,eq⟩ := b.survey e inf_le_left inter_subset_left sub
  obtain ⟨s',eq'⟩ := b'.survey e' inf_le_right inter_subset_right sub'
  have h := b.ready e inter_subset_left sub
  have h' := b'.ready e' inter_subset_right sub'
  have hk : 0 < k := by omega
  let o : Fin n := ⟨0,(f ⟨0,hk⟩).pos⟩
  let o' : Fin n' := ⟨0,(g ⟨0,hk⟩).pos⟩
  -- Keep the paths with their first gate on one side.
  obtain ⟨α,β,W₁,r₁⟩ := b.linked_across b' e e' dis link
  obtain ⟨γ,inj,side⟩ := halved (f ∘ α) large
  obtain ⟨δ,rev,up,down,across⟩ := (r₁.pick inj).ordered (f := (f ∘ α) ∘ γ) (g := (g ∘ β) ∘ γ)
    o o' hw (Nat.lt_succ_self _)
  have bands := dis.mono (b.held e 1 (c-1) (by omega)) (b'.held e' 1 (c'-1) (by omega))
  have off := dis.mono (b.held e c q le_rfl) (b'.held e' c' q le_rfl)
  obtain ⟨M,m,u,Q,i,x,d₂,A,T₀,X,Y,F,v,v',paid,dry,dry'⟩ :=
    s.guarded_two s' h h' room hw up down across dis bands off t 0 0 wide
      (by omega) (by omega) no
  have old := e.channel_rim (Nat.le_add_right c q)
  have old' := e'.channel_rim (Nat.le_add_right c' q)
  have order := paid.chosen.pair u.upper u.lower
  have ins := paid.chosen.insert
  have lab := paid.chosen.label
  have few := lab.order
  have final := paid.chosen.final
  have lad := ins.ladder lab paid.chosen.intact
  have agree := b.agrees b'
  have actual := ins.restrict agree
  have clear := b.active_clear (b.sheltered eq dry)
  have clear' := b'.active_clear (b'.sheltered eq' dry')
  rw [old,old'] at order actual
  obtain ⟨M₁,N₁,same,same',pos,pos'⟩ := order
  -- Only the deleted vertices of the society matter.
  let dead : Set V := (M.pay (guarded t wide) Q i : Set V) ∩ b.common b'
  have less : b.common b' \ dead = b.common b' \ (M.pay (guarded t wide) Q i : Set V) := by
    ext z
    exact ⟨fun h => ⟨h.1,fun m => h.2 ⟨m,h.1⟩⟩,fun h => ⟨h.1,fun m => h.2 m.1⟩⟩
  have here : T₀ ⊆ b.common b' := ins.disk.sub.trans (ins.sub.trans sdiff_subset)
  have thread := intact_agree paid.chosen.intact agree here
  refine ⟨{
    w := w, f := (f ∘ α) ∘ γ ∘ δ, g := (g ∘ β) ∘ γ ∘ δ, rev := rev
    inc := fun x y h => Fin.lt_def.mpr (by
      simpa only [comp_apply,clock_zero (o := o) rfl] using up h)
    sorted := ?_
    side := side.imp (fun h i => h _) fun h i => h _
    l := x, pos := by omega, last := by omega
    pin := m.pin, block := m.block
    upper := assigned_shift (by omega) (Nat.le_add_right c q) u.first
    lower := assigned_shift (by omega) (Nat.le_add_right c' q) u.second
    dead := dead
    small := ?_
    paid := inter_subset_right
    clean := ?_
    keep := A
    retain := ?_
    sub := less ▸ actual.sub
    few := less ▸ actual.small
    box := d₂, patch := T₀, X := X, Y := Y, bar := m.trace T₀
    ladder := ?_
    inside := actual.disk.sub
    meet := actual.meet
    exit := less ▸ actual.disk.exit
    atA := lab.a, atB := lab.b, atC := lab.c, atR := lab.low
    order := ⟨M₁,pos,same⟩, order' := ⟨N₁,pos',same'⟩ }⟩
  · cases rev
    · exact fun x y h => Fin.lt_def.mpr (by
      simpa only [comp_apply,clock_zero (o := o') rfl] using down h)
    exact fun x y h => Fin.lt_def.mpr (by
      simpa only [comp_apply,clock_zero (o := o') rfl] using down h)
  · refine (ncard_le_ncard inter_subset_left (toFinite _)).trans ?_
    rw [ncard_coe_finset]
    exact paid.chosen.small
  · exact (disjoint_union_right.mpr ⟨clear.symm,clear'.symm⟩).mono_left inter_subset_left
  · intro z hz
    refine actual.retain ⟨hz,fun p => ?_⟩
    rcases hz with r | r
    · exact Set.disjoint_left.mp clear (b.active.rim r) p
    exact Set.disjoint_left.mp clear' (b'.active.rim r) p
  rw [less]
  exact ⟨actual.disk.frame,thread,lad.apart,lad.high,lad.low,lad.asc,lad.desc⟩

end ThreeCuts

#print axioms halved
#print axioms intact_agree
#print axioms assigned_shift
#print axioms ThreeCuts.second_of_linked
end GNRS.Flat
