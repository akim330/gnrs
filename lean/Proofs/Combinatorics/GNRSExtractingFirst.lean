import Proofs.Combinatorics.GNRSExtractingGaps
import Proofs.Combinatorics.GNRSStripInner
import Proofs.Combinatorics.GNRSChannelAnnulusTransfer

/-!
# The first strip of a turbulent cell

Start from a crooked transaction at a far row. Root it at the gates of
row b+1, and order its paths into a monotone row. The strip theorem is
applied between rows b and b+c, in the search graph for these rows. It
gives a strip with the required number of bars, a bounded set of deleted
vertices, and a circuit that no deleted vertex touches. Thus the core of
row b+c is not damaged. All data are then read in the compressed cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u}

/-- The pins and blocks of a shifted channel are those of the old one. -/
theorem assigned_back {P H : SimpleGraph V} {n d b q c w : ℕ} {U : Channel P n d}
    (e : U.Available H b q) (hc : 1 ≤ c) (cq : c ≤ q) {f : Fin w → Fin n} {rev : Bool}
    {pin : ℕ → V} {block : ℕ → List V} (h : e.channel.Assigned c f rev pin block) :
    U.Assigned (b+c) f rev pin block := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [h.eq i,e.channel_stop hc]
  have m := h.full i
  rwa [e.channel_block cq] at m

theorem extended_id {n : ℕ} (C : Fin n → Set V) (B : Chord n → Set V) (p : Chord n) :
    extended C id B p = B p ∪ ⋃ j ∈ p, C j := by
  simp [extended]

variable [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d b c q t : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D : Column.Rotation a.P}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (b+c+q+1)).rim}

/-- One strip, found between rows b and b+c. The number of bars and the
number of spare columns may depend on the type of the strip. -/
theorem first_strip (u : a.Cuts D) (o : Oriented a.U (b+c+q+1) l)
    (live : ∀ ⦃x y⦄, (internal E T).Adj x y → x ∉ Z)
    (no : NoBiclique (internal E T) Z t) (k room : Bool → ℕ) {K₀ : ℕ} (big : 4 ≤ K₀)
    (many : (guardedWidth (t+t) (k false)+1+2*room false-1)*
      (guardedWidth (t+t) (k true)+1+2*room true-1) < K₀)
    (hb : 2*K₀+2 ≤ b) (hn : 2*K₀+2 ≤ n) (hc : 2*Mesh.jumpCost (t+t)+9 ≤ c)
    (hq : 6*(t+t)+3 ≤ q) (hd : b+c+q+1 ≤ d)
    (m : Ear.Crooked l.rest (T ∩ l.society) (a.U.wheel (b+c+q+1)).rim.get K₀) :
    ∃ (rev : Bool) (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (b+c)).rim)
      (W K : Set V), Oriented a.U (b+c) h ∧ W.ncard ≤ 2*Mesh.jumpCost (t+t) ∧
      Nonempty (Extract a h W K rev (k rev) (room rev)) := by
  -- The cuts used by the search. The paths are rooted one row later.
  obtain ⟨g₀,low⟩ := u.nest.orient b (by omega) (by omega)
  obtain ⟨g,w⟩ := u.nest.orient (b+1) (by omega) (by omega)
  obtain ⟨h,v⟩ := u.nest.orient (b+c) (by omega) (by omega)
  let cuts : ThreeCuts (internal E T) Z a.K (nodes a.L) D a.U b c q :=
    ⟨u.nest,by omega,by omega,hd,g₀,h,l,low,v,o⟩
  have up : cuts.host ≤ l.rest := o.envelope_sub u.nest v (by omega) (by omega) hd
  have real : cuts.host ≤ internal E T := fun _ _ e => (up e).1.1
  have back : ∀ ⦃x y⦄, x ∈ h.society → y ∈ h.society → cuts.host.Adj x y → h.rest.Adj x y :=
    fun _ _ s r e => h.local_edge l e s r
  obtain ⟨N,B,cr,card,p⟩ := o.in_host u.nest v w (k := K₀) (by omega) (by omega) (by omega)
    hd hn big m
  replace p : Ear.Routes cuts.host (g.gated (a.U.stop b)) (a.U.stop b) N B := p
  obtain ⟨rev,o₀,row,sorted,wide⟩ := cr.long_row (fun r => guardedWidth (t+t) (k r)+1) room
    (fun _ => Nat.succ_pos _) (card ▸ many)
  let e := cuts.available
  have one : 1 ≤ c := by omega
  have cq : c ≤ c+q := Nat.le_add_right _ _
  have rim : (e.channel.wheel c).rim = (a.U.wheel (b+c)).rim := e.channel_rim cq
  obtain ⟨s,side⟩ := cuts.survey e le_rfl Set.Subset.rfl Set.inter_subset_left
  have early : g.gated (a.U.stop b) ⊆ h.coreᶜ :=
    v.early u.nest w (by omega) (by omega) (by omega)
  have place : g.gated (a.U.stop b) ⊆ h.society :=
    fun _ x => h.society_iff.mpr (.inl (early x))
  have cut : g.gated (a.U.stop b) ∩ e.channel.band 1 (c-1) ⊆
      Set.range (e.channel.stop (1-1)) := by
    rintro x ⟨x₁ | x₁,x₂⟩
    · rw [e.channel_band (by omega)] at x₂
      exact (x₁ (w.band_core u.nest (by omega) (by omega) x₂)).elim
    exact x₁
  obtain ⟨S,marks,wheel,Z₀,i,x,box,A,T₀,X,Y,F,r,charged,dry,bypass⟩ :=
    s.guarded_one (cuts.ready e Set.Subset.rfl Set.inter_subset_left) hq (Nat.succ_pos _)
      row sorted (D := g.gated (a.U.stop b)) (H := cuts.host) (B₀ := B) p place cut
      (fun _ _ _ _ f => f) (k rev) 0 (Nat.le_succ _) (by omega) (cuts.excludes no)
  let W := guarded (w := guardedWidth (t+t) (k rev)+1) (k rev) (Nat.le_succ _)
  -- The deleted vertices avoid the core of a row before row b+c.
  have off : Disjoint h.core (S.pay W Z₀ i : Set V) := by
    have r₁ := dry.low
    have r₂ := dry.space
    obtain ⟨g₁,v₁⟩ := u.nest.orient (b+r) (by omega) (by omega)
    exact (v₁.protected_core side dry).mono_left fun y hy =>
      (v.strict u.nest v₁ (by omega) (by omega) (by omega) hy).1
  have hosts : Hosts a h cuts.host (S.pay W Z₀ i : Set V) :=
    Hosts.of_paid le_sup_left back live off
  have label := charged.chosen.label
  have ins : Insert cuts.host h.society (nodes (a.U.wheel (b+c)).rim)
      (S.pay W Z₀ i : Set V) box A T₀ X Y F :=
    (congrArg (fun R => Insert cuts.host h.society R (S.pay W Z₀ i : Set V) box A T₀ X Y F)
      (congrArg nodes rim)).mp charged.chosen.insert
  have ladder := charged.chosen.insert.ladder label charged.chosen.intact
  have rot : (a.U.wheel (b+c)).rim ~r (e.channel.wheel c).rim := by rw [rim]
  have order := rot.trans wheel.order
  obtain ⟨A₁,A₂,p₁,p₂,same,places⟩ := charged.both_gaps rev order
  have n₁ := charged.chosen.initial
  have n₂ := charged.chosen.final
  have n₃ := label.order
  refine ⟨rev,h,(S.pay W Z₀ i : Set V),A ∩ T ∪ h.core,v,?_,⟨{
    trim := hosts.shrink ins
    core := Set.subset_union_right
    N := N
    B := extended (a.U.privatePath (b+1) (b+c)) id B
    crooked := cr
    routes := a.later u w v (by omega) (by omega) cr.toMatching
      ⟨fun z y => ⟨(p.route z y).sub,(p.route z y).conn.mono
        (show cuts.host.induce _ ≤ (internal E T).induce _ from fun _ _ f => real f),
        (p.route z y).ends⟩,p.disjoint⟩
    o := o₀
    w := guardedWidth (t+t) (k rev)+1
    row := row
    sorted := sorted
    wide := wide
    l := x
    first := by omega
    last := by omega
    pin := marks.pin
    block := marks.block
    upper := assigned_back e one cq wheel.first
    lower := assigned_back e one cq wheel.second
    bar := marks.trace T₀
    rung := hosts.rung ins ladder label.a label.b label.c label.low
    trace := ?_
    A := A₁
    A' := A₂
    long := p₁
    long' := p₂
    order := same
    bypass := ?_ }⟩⟩
  · rw [Set.ncard_coe_finset]
    exact charged.chosen.small
  · -- A bar consists of a part of a path and of parts of two columns.
    intro j jw _ _ y hy
    have legs (i : Fin n) : nodes (e.channel.leg 1 c i) ⊆ a.U.privatePath (b+1) (b+c) i := by
      rw [e.channel_leg le_rfl one cq]
      exact a.U.leg_sub (by omega) (by omega) i
    rw [extended_id]
    rcases (wheel.traces ⟨j,jw⟩).sub hy.1 with (z | z) | z
    · exact .inr (Set.mem_biUnion (Finset.mem_insert_self _ _) (legs _ z))
    · exact .inr (Set.mem_biUnion
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (legs _ z))
    exact .inl z
  intro planar z hz
  obtain ⟨y⟩ := bypass z hz
  obtain ⟨before,after⟩ := places planar
  exact hosts.bypass (congrArg nodes rim) ins charged.inside y
    (by have := dry.space; omega) before after

#print axioms assigned_back
#print axioms extended_id
#print axioms first_strip

end Active
end GNRS.Tiles
