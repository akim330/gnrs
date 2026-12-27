import Proofs.Combinatorics.GNRSBendMove

/-!
# Rerouting one or two ends of a crooked transaction

For the two-port lemma in the KTW section on crooked transactions,
suppose neither port can be used singly. Its target chord must have
both ends bracketed by other chords. The brackets use opposite bank
cuts and are different chords. There is therefore only one possible
target. Moving the two cuts separately allows both ports to be used
at once, with either prescribed assignment to the two original ends.
-/

namespace GNRS.Bend

variable {n : ℕ} {M N : Family n} {p q : Chord n} {a b c d s t u v w x y z : Fin n}

/-- Either way of hitting this chord from the spare port fails. -/
def Fails (M : Family n) (p : Chord n) (w : Fin n) : Prop :=
  ∀ u ∈ p, ¬ Crooked (insert {u,w} (M.erase p))

/-- Pointwise bank membership tests give the same split predicate. -/
theorem split_iff_bank (_ne : a ≠ b) :
    Split s t a b ↔ ((a < s ↔ a < t) ↔ ¬(b < s ↔ b < t)) := by
  unfold Split Through Between
  omega

/-- One endpoint of a chord lies opposite any given spare port. -/
theorem Split.one (h : Split s t a b) (ab : a ≠ b) (aw : a ≠ w) (bw : b ≠ w) :
    Split s t a w ∨ Split s t b w := by
  rw [split_iff_bank ab] at h
  rw [split_iff_bank aw,split_iff_bank bw]
  grind

/-- The added port must lie strictly outside the two half-gaps
forming a bracket when it cannot move to the bracketed point. -/
private theorem outside_of_gap (B : Bracket M x a b) (ne : w ≠ x)
    (far : ¬ Gap M x w) (back : ¬ Gap M w x) : ¬ Between a w b := by
  intro awb
  rcases B.mid.part awb ne with awx | xwb
  · exact back (fun y hy wyx => B.leftGap y hy (awx.right wyx))
  exact far (fun y hy xyw => B.rightGap y hy (xwb.left xyw))

/-- If `u` or `v` is an endpoint of a deleted chord, an empty arc
between them cannot have contained its other end. -/
private theorem restore_gap (h : Crooked M) (hp : p ∈ M) (endpt : u ∈ p ∨ v ∈ p)
    (gap : Gap (M.erase p) u v) : Gap M u v := by
  have lost : ∀ y, Marked M y → Between u y v → y ∈ p := by
    intro y hy uyv
    by_contra out
    exact gap y (hy.erase out) uyv
  intro y hy uyv
  have yp := lost _ hy uyv
  rcases endpt with up | vp
  · have ne := uyv.distinct.1
    obtain ⟨z,hz,uzy⟩ := h.nonperipheral p hp u up y yp ne
    have zp := lost z hz (uyv.left uzy)
    rw [h.toMatching.pair hp up yp ne] at zp
    simp [uzy.distinct.1.symm,uzy.distinct.2.1] at zp
  have ne := uyv.distinct.2.1
  obtain ⟨z,hz,yzv⟩ := h.nonperipheral p hp y yp v vp ne
  have zp := lost z hz (uyv.right yzv)
  rw [h.toMatching.pair hp yp vp ne] at zp
  simp [yzv.distinct.1.symm,yzv.distinct.2.1] at zp

namespace Fails

variable (bad : Fails M p w) (h : Crooked M) (hp : p ∈ M) (hw : ¬ Marked M w)
include bad h hp hw

/-- Each old endpoint is separated from the spare port on both sides
by marks of the other chords. Otherwise the endpoint could move to it. -/
theorem far (hx : x ∈ p) : ¬ Gap (M.erase p) x w ∧ ¬ Gap (M.erase p) w x := by
  obtain ⟨y,hy,ne⟩ := h.toMatching.other hp hx
  have eq := h.toMatching.pair hp hy hx ne.symm
  have fail : ¬(Gap M x w ∨ Gap M w x) := by
    intro gap
    have good := h.move (eq ▸ hp) hw gap
    rw [← eq] at good
    exact bad y hy good
  exact ⟨fun g => fail (.inl (restore_gap h hp (.inl hx) g)),
         fun g => fail (.inr (restore_gap h hp (.inr hx) g))⟩

/-- In particular either opposite open arc has an actual witness,
even after removing the whole target chord. -/
theorem witnesses (hx : x ∈ p) :
    (∃ y, Marked (M.erase p) y ∧ Between x y w) ∧
    (∃ y, Marked (M.erase p) y ∧ Between w y x) := by
  obtain ⟨f,g⟩ := bad.far h hp hw hx
  constructor
  · by_contra miss
    exact f (fun y hy xyw => miss ⟨y,hy,xyw⟩)
  by_contra miss
  exact g (fun y hy wyx => miss ⟨y,hy,wyx⟩)

theorem outside (hx : x ∈ p) (B : Bracket M x a b) : ¬ Between a w b := by
  obtain ⟨f,g⟩ := bad.far h hp hw hx
  have sub : M.erase p ⊆ M := Finset.erase_subset _ _
  exact outside_of_gap B (fun e => hw ⟨p,hp,e.symm ▸ hx⟩)
    (fun gap => f (fun z hz => gap z (hz.mono sub)))
    (fun gap => g (fun z hz => gap z (hz.mono sub)))

end Fails

/-- A port beyond the ends of a bracket can be put opposite its middle
point by putting the bank cut just before or just after that point. No
chord whose endpoints are outside the open bracket is affected. -/
theorem Bracket.adjust (B : Bracket M x a b) (hs : Through a s b)
    (wout : ¬ Between a w b) (wx : w ≠ x)
    (banks : Banks N s t) (out : ∀ y, Marked N y → ¬ Between a y b) :
    ∃ s', Banks (insert {x,w} N) s' t := by
  have ex : ∃ s', Through a s' b ∧ Split s' t x w := by
    by_cases ht : Through x t w
    · refine ⟨x,.inl B.mid,?_⟩
      unfold Split
      have empty : ¬ Through x x w := by unfold Through Between; omega
      exact iff_of_false empty (not_not.mpr ht)
    have xb : Through x b w := by
      have mid := B.mid
      unfold Through Between at *
      omega
    exact ⟨b,.inr ⟨B.mid.distinct.2.2,rfl⟩,iff_of_true xb ht⟩
  obtain ⟨s',inside,split⟩ := ex
  have h' : Banks N s' t := by
    intro q hq c hc d hd ne
    unfold Split
    rw [inside.slide hs (out c ⟨q,hq,hc⟩) (out d ⟨q,hq,hd⟩)]
    exact banks q hq c hc d hd ne
  exact ⟨s',h'.insert split⟩

/-- On deleting a bracketed chord there is no remaining mark
inside its bracket. -/
theorem Bracket.empty (B : Bracket M x a b) (h : Matching M)
    (hp : p ∈ M) (hx : x ∈ p) (z : Fin n) (hz : Marked (M.erase p) z) :
    ¬ Between a z b := by
  intro azb
  have e := B.only z (hz.mono (Finset.erase_subset _ _)) azb
  exact h.spare hp hx (e ▸ hz)

namespace Fails

variable (bad : Fails M p w) (h : Crooked M) (hp : p ∈ M) (hw : ¬ Marked M w)
include bad h hp hw

/-- If the bank condition holds for a failed choice of endpoint,
some old chord must have become peripheral. Its bracket contains
the dropped endpoint, since the other endpoint is still marked. -/
theorem obstruction (hx : x ∈ p) (hy : y ∈ p) (ne : x ≠ y)
    (tr : Transaction (insert {y,w} (M.erase p))) :
    ∃ a b, Bracket M x a b := by
  by_contra none
  let N : Family n := insert {y,w} (M.erase p)
  have sub : M.erase p ⊆ N := Finset.subset_insert _ _
  have keep : Marked N y := ⟨_,Finset.mem_insert_self _ _,by simp⟩
  apply bad y hy
  refine ⟨h.toMatching.hit hp hy hw,tr,?_⟩
  intro q hq a ha b hb ab
  rcases Finset.mem_insert.mp hq with rfl | hq
  · obtain ⟨⟨c,hc,ycw⟩,⟨d,hd,wdy⟩⟩ := bad.witnesses h hp hw hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ab rfl).elim
    · exact ⟨_,hc.mono sub,ycw⟩
    · exact ⟨_,hd.mono sub,wdy⟩
    exact (ab rfl).elim
  by_contra missed
  have gap : Gap N a b := fun z hz azb => missed ⟨z,hz,azb⟩
  obtain ⟨z,hz,B⟩ := h.bracket hp (Finset.mem_erase.mp hq).2 ha hb ab
    (fun z hz => gap z (hz.mono sub))
  rw [h.toMatching.pair hp hx hy ne] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact none ⟨a,b,B⟩
  exact gap _ keep B.mid

/-- A bracket at one end lets the other replacement satisfy the
bank condition. This provides the bracket at the opposite end. -/
theorem opposite (hx : x ∈ p) (hy : y ∈ p) (ne : x ≠ y)
    (B : Bracket M x a b) : ∃ c d, Bracket M y c d := by
  apply bad.obstruction h hp hw hy hx ne.symm
  obtain ⟨s,t,banks⟩ := h.transaction
  have wx : w ≠ x := fun e => hw ⟨p,hp,e.symm ▸ hx⟩
  have kept := banks.mono (Finset.erase_subset p M)
  rcases B.cut banks with hs | ht
  · obtain ⟨s',ok⟩ := B.adjust hs (bad.outside h hp hw hx B) wx kept
      (B.empty h.toMatching hp hx)
    exact ⟨s',t,ok⟩
  obtain ⟨t',ok⟩ := B.adjust ht (bad.outside h hp hw hx B) wx kept.symm
    (B.empty h.toMatching hp hx)
  exact ⟨t',s,ok⟩

/-- Both endpoints must be bracketed if both replacements fail. -/
theorem bracket (hx : x ∈ p) : ∃ a b, Bracket M x a b := by
  obtain ⟨y,hy,ne⟩ := h.toMatching.other hp hx
  obtain ⟨s,t,banks⟩ := h.transaction
  have xw : x ≠ w := fun e => hw ⟨p,hp,e ▸ hx⟩
  have yw : y ≠ w := fun e => hw ⟨p,hp,e ▸ hy⟩
  have kept := banks.mono (Finset.erase_subset p M)
  rcases (banks p hp x hx y hy ne).one ne xw yw with xs | ys
  · obtain ⟨a,b,B⟩ :=
      bad.obstruction h hp hw hy hx ne.symm ⟨s,t,kept.insert xs⟩
    exact bad.opposite h hp hw hy hx ne.symm B
  exact bad.obstruction h hp hw hx hy ne ⟨s,t,kept.insert ys⟩

end Fails

/-- Reversing the labels of the cuts if necessary, the first end
of a failed chord is bracketed at the first cut, and the second end
at the other cut. -/
theorem Fails.locate (bad : Fails M p w) (h : Crooked M) (hp : p ∈ M)
    (hw : ¬ Marked M w) (hx : x ∈ p) (hy : y ∈ p) (ne : x ≠ y) :
    ∃ s t a b c d, Banks M s t ∧ Bracket M x a b ∧ Bracket M y c d ∧
      Through a s b ∧ Through c t d := by
  obtain ⟨a,b,B⟩ := bad.bracket h hp hw hx
  obtain ⟨c,d,D⟩ := bad.bracket h hp hw hy
  obtain ⟨s,t,banks⟩ := h.transaction
  rcases B.cut banks with hs | ht
  · exact ⟨s,t,a,b,c,d,banks,B,D,hs,(D.cut banks).resolve_left
      (B.separate h.toMatching hp hx hy ne D hs)⟩
  exact ⟨t,s,a,b,c,d,banks.symm,B,D,ht,(D.cut banks).resolve_right
    (B.separate h.toMatching hp hx hy ne D ht)⟩

/-- A single chord cannot give both brackets of a failed chord.
If its opposite arcs held the two ends, one arc would also hold
the spare port. -/
theorem Fails.distinct (bad : Fails M p w) (h : Crooked M) (hp : p ∈ M)
    (hw : ¬ Marked M w) (hx : x ∈ p) (hy : y ∈ p) (ne : x ≠ y)
    (B : Bracket M x a b) (D : Bracket M y c d) :
    ({a,b} : Chord n) ≠ {c,d} := by
  intro equal
  have cm : c ∈ ({a,b} : Chord n) := equal.symm ▸ (show c ∈ ({c,d} : Chord n) by simp)
  have dm : d ∈ ({a,b} : Chord n) := equal.symm ▸ (show d ∈ ({c,d} : Chord n) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at cm dm
  have cd := D.mid.distinct.2.2
  rcases cm with rfl | rfl <;> rcases dm with rfl | rfl
  · exact cd rfl
  · exact ne (B.only y ⟨p,hp,hy⟩ D.mid).symm
  · have out := bad.outside h hp hw hx B
    have back := bad.outside h hp hw hy D
    have cw : c ≠ w := fun e => hw (e ▸ D.leftMark)
    have dw : d ≠ w := fun e => hw (e ▸ D.rightMark)
    unfold Between at out back
    omega
  exact cd rfl

/-- If a different chord has a bracket using the same cut, that
chord must itself be the first bracket. -/
private theorem owner (h : Matching M) (hp : p ∈ M) (hq : q ∈ M)
    (ne : p ≠ q) (hx : x ∈ p) (hu : u ∈ q)
    (B : Bracket M x a b) (U : Bracket M u c d)
    (hs : Through a s b) (ks : Through c s d) : ({a,b} : Chord n) = q := by
  have xu : x ≠ u := fun e => ne (h.unique hp hq hx (e.symm ▸ hu))
  exact h.unique B.chord hq (B.overlap ⟨p,hp,hx⟩ U ⟨q,hq,hu⟩ hs ks xu) hu

/-- Two failed hits have the same target chord. There are only two
cuts, and a second failed chord would have to be both distinct brackets
of the first. -/
theorem Fails.unique (bad : Fails M p w) (other : Fails M q z)
    (h : Crooked M) (hp : p ∈ M) (hq : q ∈ M) (hw : ¬ Marked M w)
    (hz : ¬ Marked M z) : p = q := by
  by_contra ne
  obtain ⟨x,y,xy,hxy⟩ := Finset.card_eq_two.mp (h.two _ hp)
  obtain ⟨u,v,uv,huv⟩ := Finset.card_eq_two.mp (h.two _ hq)
  have hx : x ∈ p := by simp [hxy]
  have hy : y ∈ p := by simp [hxy]
  have hu : u ∈ q := by simp [huv]
  have hv : v ∈ q := by simp [huv]
  obtain ⟨s,t,a,b,c,d,banks,B,D,hs,ht⟩ := bad.locate h hp hw hx hy xy
  obtain ⟨i,j,U⟩ := other.bracket h hq hz hu
  obtain ⟨k,l,V⟩ := other.bracket h hq hz hv
  have diff := bad.distinct h hp hw hx hy xy B D
  rcases U.cut banks with us | ut
  · have vt := (V.cut banks).resolve_left (U.separate h.toMatching hq hu hv uv V us)
    exact diff ((owner h.toMatching hp hq ne hx hu B U hs us).trans
      (owner h.toMatching hp hq ne hy hv D V ht vt).symm)
  have vs := (V.cut banks).resolve_right (U.separate h.toMatching hq hu hv uv V ut)
  exact diff ((owner h.toMatching hp hq ne hx hv B V hs vs).trans
    (owner h.toMatching hp hq ne hy hu D U ht ut).symm)

section Double

/-- Moving the second cut leaves the first newly formed chord intact. -/
private theorem both_banks (bad : Fails M p w) (other : Fails M p z)
    (h : Crooked M) (hp : p ∈ M) (hw : ¬ Marked M w) (hz : ¬ Marked M z)
    (hx : x ∈ p) (hy : y ∈ p) (xy : x ≠ y) :
    Transaction (insert {x,w} (insert {y,z} (M.erase p))) := by
  obtain ⟨s,t,a,b,c,d,banks,B,D,hs,ht⟩ := bad.locate h hp hw hx hy xy
  have wx : w ≠ x := fun e => hw ⟨p,hp,e.symm ▸ hx⟩
  have zy : z ≠ y := fun e => hz ⟨p,hp,e.symm ▸ hy⟩
  have kept := banks.mono (Finset.erase_subset p M)
  obtain ⟨t',first⟩ := D.adjust ht (other.outside h hp hz hy D) zy kept.symm
    (D.empty h.toMatching hp hy)
  have out : ∀ r, Marked (insert {y,z} (M.erase p)) r → ¬ Between a r b := by
    intro r mr
    rw [Marked.insert_iff] at mr
    rcases mr with mr | mr
    · simp only [Finset.mem_insert,Finset.mem_singleton] at mr
      rcases mr with rfl | rfl
      · exact fun arc => xy (B.only r ⟨p,hp,hy⟩ arc).symm
      exact other.outside h hp hz hx B
    exact B.empty h.toMatching hp hx r mr
  obtain ⟨s',second⟩ := B.adjust hs (bad.outside h hp hw hx B) wx first.symm out
  exact ⟨s',t',second⟩

/-- Replacing one chord by two, with all four ports distinct. -/
theorem Matching.fork (h : Matching M) (hp : p ∈ M)
    (hw : ¬ Marked M w) (hz : ¬ Marked M z) (wz : w ≠ z)
    (hx : x ∈ p) (hy : y ∈ p) (xy : x ≠ y) :
    Matching (Insert.insert {x,w} (Insert.insert {y,z} (M.erase p))) := by
  have xw : x ≠ w := fun e => hw ⟨p,hp,e ▸ hx⟩
  have xz : x ≠ z := fun e => hz ⟨p,hp,e ▸ hx⟩
  have wy : w ≠ y := fun e => hw ⟨p,hp,e.symm ▸ hy⟩
  refine (h.hit hp hy hz).insert ?_ ?_ xw
  · rw [Marked.insert_iff]
    exact not_or.mpr ⟨by simp [xy,xz],h.spare hp hx⟩
  rw [Marked.insert_iff]
  exact not_or.mpr ⟨by simp [wy,wz],fun m => hw (m.mono (Finset.erase_subset _ _))⟩

/-- The newly formed chord has marks on both sides even using just
the untouched chords. This statement allows either endpoint order. -/
private theorem both_sides (bad : Fails M p w) (h : Crooked M) (hp : p ∈ M)
    (hw : ¬ Marked M w) (hx : x ∈ p) (sub : M.erase p ⊆ N)
    (ha : a ∈ ({x,w} : Chord n)) (hb : b ∈ ({x,w} : Chord n)) (ab : a ≠ b) :
    ∃ z, Marked N z ∧ Between a z b := by
  obtain ⟨⟨c,hc,xcy⟩,⟨d,hd,ydx⟩⟩ := bad.witnesses h hp hw hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (ab rfl).elim
  · exact ⟨_,hc.mono sub,xcy⟩
  · exact ⟨_,hd.mono sub,ydx⟩
  exact (ab rfl).elim

/-- Two failed single hits permit a split with the specified pairing.
Every original endpoint remains marked in the new family. -/
theorem Fails.fork (bad : Fails M p w) (other : Fails M p z)
    (h : Crooked M) (hp : p ∈ M)
    (hw : ¬ Marked M w) (hz : ¬ Marked M z) (wz : w ≠ z)
    (hx : x ∈ p) (hy : y ∈ p) (xy : x ≠ y) :
    Crooked (insert {x,w} (insert {y,z} (M.erase p))) := by
  let N : Family n := insert {x,w} (insert {y,z} (M.erase p))
  have sub : M.erase p ⊆ N :=
    Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  have keep : ∀ r, Marked M r → Marked N r := by
    intro r mr
    by_cases rp : r ∈ p
    · rw [h.toMatching.pair hp hx hy xy] at rp
      simp only [Finset.mem_insert,Finset.mem_singleton] at rp
      rcases rp with rfl | rfl
      · exact ⟨{r,w},by simp [N],by simp⟩
      exact ⟨{r,z},by simp [N],by simp⟩
    exact (mr.erase rp).mono sub
  refine ⟨h.toMatching.fork hp hw hz wz hx hy xy,both_banks bad other h hp hw hz hx hy xy,?_⟩
  intro q hq a ha b hb ab
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact both_sides bad h hp hw hx sub ha hb ab
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact both_sides other h hp hz hy sub ha hb ab
  obtain ⟨r,mr,arb⟩ := h.nonperipheral q (Finset.mem_erase.mp hq).2 a ha b hb ab
  exact ⟨r,keep r mr,arb⟩

end Double

/-- Endpoint form of KTW `crookedmcdonalds`. The two different spare
ports `w,z` hit `p,q` respectively. The caller can order the ends
`a,b` of `p` according to which subpaths are disjoint if `p = q`. -/
theorem Crooked.reroute (h : Crooked M) (hp : p ∈ M) (hq : q ∈ M)
    (hw : ¬ Marked M w) (hz : ¬ Marked M z) (wz : w ≠ z)
    (ha : a ∈ p) (hb : b ∈ p) (ab : a ≠ b) :
    (∃ u ∈ p, Crooked (insert {u,w} (M.erase p))) ∨
    (∃ v ∈ q, Crooked (insert {v,z} (M.erase q))) ∨
    (p = q ∧ Crooked (insert {a,w} (insert {b,z} (M.erase p)))) := by
  by_cases ok : ∃ u ∈ p, Crooked (insert {u,w} (M.erase p))
  · exact .inl ok
  right
  by_cases good : ∃ v ∈ q, Crooked (insert {v,z} (M.erase q))
  · exact .inl good
  have bad : Fails M p w := fun u hu k => ok ⟨u,hu,k⟩
  have other : Fails M q z := fun v hv k => good ⟨v,hv,k⟩
  have e := bad.unique other h hp hq hw hz
  subst q
  exact .inr ⟨rfl,bad.fork other h hp hw hz wz ha hb ab⟩

/-- A single hit keeps the size of the family. -/
theorem hit_card (hp : p ∈ M) (hw : ¬ Marked M w) (u : Fin n) :
    (insert {u,w} (M.erase p)).card = M.card := by
  have fresh : ({u,w} : Chord n) ∉ M.erase p :=
    fun mem => hw ⟨_, (Finset.mem_erase.mp mem).2, by simp⟩
  rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_add_one hp]

/-- The two-chord choice increases the size by one. -/
theorem fork_card (hp : p ∈ M) (hb : b ∈ p)
    (hw : ¬ Marked M w) (hz : ¬ Marked M z) (wz : w ≠ z) (a : Fin n) :
    (insert {a,w} (insert {b,z} (M.erase p))).card = M.card + 1 := by
  have wb : w ≠ b := fun e => hw ⟨p,hp,e.symm ▸ hb⟩
  have fresh : ({a,w} : Chord n) ∉ insert {b,z} (M.erase p) := by
    intro mem
    rcases Finset.mem_insert.mp mem with eq | mem
    · have ww : w ∈ ({a,w} : Chord n) := by simp
      rw [eq] at ww
      simp [wb,wz] at ww
    exact hw ⟨_,(Finset.mem_erase.mp mem).2,by simp⟩
  rw [Finset.card_insert_of_notMem fresh,hit_card hp hz]

#print axioms Crooked.reroute
#print axioms Fails.unique
#print axioms Fails.fork
#print axioms hit_card
#print axioms fork_card

end GNRS.Bend
