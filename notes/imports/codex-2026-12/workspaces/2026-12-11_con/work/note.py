from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.colors import HexColor
from pathlib import Path
import re
for name,fn in [('G','georgia'),('GB','georgiab'),('GI','georgiai'),('S','segoeui'),('SB','segoeuib'),('M','cambria.ttc')]:
    fm.registerFont(TTFont(name,'C:/Windows/Fonts/'+fn+('.ttf' if '.' not in fn else '')))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GB')
out='outputs/real-trinomial-towers.pdf'
c=canvas.Canvas(out,pagesize=(612,792))
c.setTitle('Totally real quintics in towers of real trinomial roots')
ink='#152439';teal='#086660'; pale='#EAF4F2';slate='#4F6276'
x=52; w=508
def col(s): return HexColor(s)
def line(y):
    c.setStrokeColor(col('#A9C4C7'));c.setLineWidth(.6);c.line(x,y,560,y)
def label(X,Y,s,font='SB',size=9,color=teal):
    c.setFillColor(col(color));c.setFont(font,size);c.drawString(X,Y,s)
def page(i,title):
    global y
    label(x,753,'GALOIS THEORY     /     REAL ALGEBRAIC NUMBERS')
    label(494,753,'NOTE    0%d / 06'%i,'SB',8.6,slate)
    line(742);line(47)
    label(x,30,'Real trinomial towers   /   MathOverflow 518307','S',9,slate)
    label(480,30,'11 December 2026','S',8.5,slate)
    label(x,705,title,'G',22,ink);y=685
def end():
    print(c.getPageNumber(),y)
    c.showPage()
def p(s,sz=11.7,lead=17.6,gap=9,box=False,face='G',color=ink):
    global y
    pad=12 if box else 0
    s=re.sub(r'([∩∈⊂⊆∉≥≤↦→≠∪∑∏∞⇒∼≅⌈⌉⌊⌋Δ∣∃∀ℚℝ∤⊳◁∧∝×−])',r'<font name="M">\1</font>',s)
    para=Paragraph(s,ParagraphStyle('p',fontName=face,fontSize=sz,leading=lead,textColor=col(color)))
    h=para.wrap(w-2*pad,800)[1]
    if box:
        c.setFillColor(col(pale));c.rect(x,y-h-2*pad,w,h+2*pad,fill=1,stroke=0)
    para.drawOn(c,x+pad,y-h-pad);y-=h+2*pad+gap
def head(s):
    global y
    y-=15;label(x,y,s,'SB',12.5);y-=8
def eq(s):
    global y
    c.setFont('M',13.3);c.setFillColor(col(teal));c.drawCentredString(306,y-13,s);y-=24
def ref(title,url):
    return '<link color="#086660" href="'+url+'"><u>'+title+'</u></link>'
page(1,'Totally real quintics in real trinomial towers')
p('Let <i>L</i> be the real part of the maximal solvable extension of ℚ. Let <i>E</i> be the splitting field of a totally real irreducible quintic over ℚ with group <i>S</i><sub>5</sub>. We ask how a real tower starting at <i>L</i> can first acquire a root of this quintic. This is the five-real-root case of '+ref('MathOverflow 518307','https://mathoverflow.net/questions/518307')+'.')
head('The one parameter that matters')
p('For a trinomial <i>x</i><super>n</super> + <i>ax</i> + <i>b</i> with <i>ab</i> ≠ 0, put <i>x</i> = (−<i>b</i>/<i>a</i>)<i>z</i>. The equation becomes')
eq('zⁿ = t(z − 1),                  t = b/(−b/a)ⁿ.')
p('Thus the scale may depend arbitrarily on earlier steps. Call <i>t</i> the normalized parameter. Allow unrestricted real trinomial steps of degree at most nine, arbitrary real radicals and all real roots of polynomials of degree at most four. These also cover the degenerate cases <i>ab</i> = 0.')
p('<b>Theorem 1.</b> Suppose all trinomial steps of degree at least ten have <i>t</i> ∈ <i>L</i>. If the tower reaches a root of the quintic, then for one such step, <i>E</i> is contained in the splitting field over ℚ(<i>t</i>) of a single irreducible factor of <i>z</i><super>n</super> − <i>tz</i> + <i>t</i> having a real root.<br/><br/>If all those steps have degree at most fifteen, at most two of the normalized real roots used in the tower suffice over <i>L</i>, followed by equations of degree at most four, to recover all of <i>E</i>. For a cap of eleven, one root suffices.',box=True)
p('<b>Theorem 2.</b> Fix any real number field <i>k</i> and any finite degree cap <i>N</i>. For degree ten require [<i>k</i>(<i>t</i>) : <i>k</i>] ≤ 2. For degrees 11 through <i>N</i> require [<i>k</i>(<i>t</i>) : <i>k</i>] ≤ 9. Only finitely many distinct fields <i>E</i> can be reached, regardless of tower length. Here the parameters need not be solvable. Page 6 gives stronger bounds for solvable parameters.',box=True)
head('Scope')
p('The second theorem keeps the target degree fixed at five as the cap increases. Infinitely many such fields exist, for instance by Hilbert irreducibility with real approximation and disjointness applied to the general quintic. The exceptional set here may depend on <i>k</i> and <i>N</i>. Neither theorem decides whether unrestricted trinomial closure is real closed.')
end()
page(2,'Why a single factor must account for the field')
head('1    Low degrees cannot be the first step')
p('Let <i>F</i> be a real intermediate field containing <i>L</i> with Gal(<i>EF</i>/<i>F</i>) = <i>A</i><sub>5</sub>. This holds initially because the discriminant is positive and the maximal solvable quotient of <i>S</i><sub>5</sub> has order two. If adjoining a real root <i>u</i> decreases the group, then')
eq('D = EF ∩ F(u)     has     [D : F] ≥ 5.')
p('Indeed, every proper subgroup of <i>A</i><sub>5</sub> has index at least five. Every <i>F</i>-embedding of <i>D</i> is real. If [<i>F</i>(<i>u</i>) : <i>D</i>] were odd, every such embedding would extend to a real embedding of <i>F</i>(<i>u</i>). This would give at least five distinct real roots of the trinomial, which has at most three by Rolle’s theorem. Hence the degree is even and [<i>F</i>(<i>u</i>) : <i>F</i>] ≥ 10. Equations of degree at most four are harmless by index alone. A real radical also preserves the group since its normal closure over <i>F</i> is solvable.')
head('2    A quotient of a compositum')
p('Write <i>Q</i> for either <i>A</i><sub>5</sub> or <i>S</i><sub>5</sub>. Every nontrivial normal subgroup of <i>Q</i> contains <i>A</i><sub>5</sub>, whose centralizer in <i>Q</i> is trivial. If a group maps onto <i>Q</i> and finitely many normal subgroups have trivial intersection, one of them has trivial image. For two subgroups this follows because their images commute. Induction gives the general case. In particular, a Galois extension with group <i>Q</i> inside a compositum of Galois extensions lies inside one factor.')
head('3    Move the high-degree splitting fields to the base')
p('Take a Galois extension <i>B</i>/<i>k</i> containing <i>L</i> and all high-degree parameters, with Gal(<i>EB</i>/<i>B</i>) = <i>A</i><sub>5</sub>. For Theorem 1 take <i>k</i> = ℚ and <i>B</i> = ℚ<super>solv</super>. For each high step take the splitting field <i>K</i><sub>j</sub> over <i>k</i>(<i>t</i><sub>j</sub>) of the irreducible factor containing its chosen normalized real root. Put <i>C</i> = <i>B</i> ∏<i>K</i><sub>j</sub>. This extension is Galois over <i>B</i>.')
p('If <i>E</i> is not contained in <i>C</i>, simplicity gives Gal(<i>EC</i>/<i>C</i>) = <i>A</i><sub>5</sub>. Starting at <i>C</i> ∩ ℝ, replay the tower. Each high step is already available up to its scale, and Section 1 excludes a first decrease at any other step. This contradicts reaching a quintic root. Thus <i>E</i> ⊆ <i>C</i>.')
p('Section 2 over <i>B</i> gives <i>E</i> ⊆ <i>BK</i><sub>j</sub> for one <i>j</i>. Apply it again over <i>k</i>(<i>t</i><sub>j</sub>) to the two Galois fields <i>B</i> and <i>K</i><sub>j</sub>. The target group contains <i>A</i><sub>5</sub>, and <i>E</i> is not contained in <i>B</i>. Hence <i>E</i> ⊆ <i>K</i><sub>j</sub>.')
end()

page(3,'The possible actions on a real factor')
p('Let <i>H</i> act transitively and faithfully on <i>r</i> letters. Suppose there is a surjection φ from <i>H</i> onto <i>Q</i> as on page 2, and an element <i>c</i> of its kernel fixing between one and three letters. In the application, the letters are roots of the factor, φ is restriction to the target field after base change, and <i>c</i> is complex conjugation.')
p('<b>Lemma.</b> If <i>r</i> ≤ 15, the letters form five or six pairs. The induced action on the pairs identifies the quotient <i>Q</i> faithfully, and the kernel acts by flips within pairs.',box=True)
head('4    Small primitive actions')
p('A primitive group of degree 5 through 15 cannot map onto <i>Q</i> with nontrivial kernel. To see this, take a minimal nontrivial normal subgroup <i>U</i> of <i>H</i> inside the kernel. It is transitive. If abelian, it is elementary abelian and regular, so <i>r</i> = <i>p</i><super>d</super> and <i>H</i>/<i>U</i> embeds in GL(<i>d</i>, <i>p</i>). The prime-degree cases are cyclic there, and for 8 and 9 the linear group orders are 168 and 48, neither divisible by five.')
p('Otherwise <i>U</i> is a direct product of isomorphic nonabelian simple groups. Each factor is transitive. Indeed, its orbits have size at least five, and if there were several, the other factors would act transitively on them, requiring at least five orbits. Two commuting transitive factors would be regular, impossible since their orders are at least 60. Thus <i>U</i> is simple. Its centralizer in <i>H</i> is trivial, as a nontrivial centralizer would be transitive and force regularity. Now <i>H</i>/<i>U</i> embeds in the solvable group Out(<i>U</i>) by '+ref('Schreier’s theorem','https://publications.rwth-aachen.de/record/853660/files/853660.pdf#page=50')+', a contradiction.')
head('5    Blocks and the real root')
p('For an imprimitive action take <i>l</i> blocks of size <i>b</i>, with kernel <i>J</i> on blocks. If φ(<i>J</i>) is nontrivial it contains <i>A</i><sub>5</sub>. By Section 2, φ restricted to <i>J</i> factors through its action on one block, hence on every block by conjugacy. Choose a block containing a fixed letter of <i>c</i>. The pointwise stabilizer of the block centralizes <i>J</i> modulo the kernel of φ, so has trivial image. Its setwise stabilizer therefore induces a transitive group on <i>b</i> letters still mapping onto <i>A</i><sub>5</sub> or <i>S</i><sub>5</sub>, with <i>c</i> fixing one to three letters.')
p('This is impossible for <i>b</i> ≤ 9. In that range a transitive group mapping onto <i>Q</i> is primitive (all imprimitive possibilities are solvable), hence maps faithfully by Section 4. So φ kills <i>J</i>. The action on <i>l</i> ≤ 7 blocks then maps faithfully onto <i>Q</i>, forcing <i>l</i> = 5 or 6 by divisibility. Every block is fixed by <i>c</i>, so <i>b</i> must be even. Since <i>r</i> ≤ 15 this gives <i>b</i> = 2.')
end()
page(4,'When two normalized roots suffice')
p('Assume now that the high steps have degrees 10 through 15 and all their parameters are in <i>L</i>. Work over <i>L</i>, so that Gal(<i>EL</i>/<i>L</i>) is <i>A</i><sub>5</sub>. Keep only the finite list of normalized real roots actually adjoined in the tower. For each, form the splitting field over <i>L</i> of its minimal polynomial.')
head('6    Which roots can matter?')
p('Combine the splitting fields that do not contain <i>E</i> into a single field <i>V</i>. By Section 2, <i>V</i> still does not contain <i>E</i>. Thus Gal(<i>EV</i>/<i>V</i>) = <i>A</i><sub>5</sub>. The same is true over the real subfield <i>V</i> ∩ ℝ. We may give ourselves this subfield in proving a lower bound.')
p('For each remaining root <i>u</i>, the lemma on page 3 applies over <i>L</i>. Let <i>D</i><sub>u</sub> be the stabilizer in <i>A</i><sub>5</sub> of the pair containing <i>u</i>. The Galois action after adjoining <i>u</i> lies in <i>D</i><sub>u</sub>. Conversely, over the fixed field of <i>D</i><sub>u</sub> in <i>EL</i>, that pair is invariant, so <i>u</i> has degree at most two.')
head('7    Five pairs or six pairs')
p('<b>Five pairs.</b> The stabilizer has order 12. It is intransitive on five letters by divisibility. The quintic therefore factors over <i>L</i>(<i>u</i>) into polynomials of degrees at most four, giving all five real roots.')
p('<b>Six pairs.</b> The stabilizer has order 10. It contains a unique subgroup <i>P</i><sub>u</sub> of order five and equals its normalizer in <i>A</i><sub>5</sub>, since there are six Sylow 5-subgroups. Two different such normalizers intersect in a group of order at most two. If two roots give different normalizers, adjoining both leaves at most quadratic equations.')
p('<b>Why the remaining case cannot succeed.</b> Suppose every remaining root gives the same normalizer, with common subgroup <i>P</i> of order five. Start at the compositum of <i>V</i> ∩ ℝ with the fixed field of <i>P</i> in <i>EL</i>. The target Galois group is exactly <i>P</i> by the disjointness just proved. Every remaining normalized root now costs at most a quadratic step, so the target group stays <i>P</i>.')
p('Replay the original tower. A decrease from <i>P</i> has index five and is impossible for trinomials of degree at most nine by the same parity argument as in Section 1. Real radicals decompose into prime radical steps. Each has degree at most the prime, and for odd primes either the radicand is a power or the binomial is irreducible. An odd-degree binomial step cannot cause a decrease by the same real-embedding argument. Thus <i>P</i> survives, contradicting the acquisition of a quintic root. This proves Theorem 1.')
end()

page(5,'Finiteness for parameters of bounded degree')
head('8    Why one can allow parameters outside the solvable closure')
p('Omit the finitely many <i>E</i> contained in the normal closure of <i>k</i>. Then Gal(<i>Ek</i>/<i>k</i>) contains <i>A</i><sub>5</sub>, and Gal(<i>EkL</i>/<i>kL</i>) equals <i>A</i><sub>5</sub>. Replay the given tower starting from <i>kL</i>. Stop just after the first decrease of this group. Every normalized parameter used in this prefix belongs to the field just before the decrease.')
p('For each such parameter of degree at most nine over <i>k</i>, its normal closure over <i>k</i> cannot contain <i>E</i>. Otherwise its transitive group maps onto Gal(<i>Ek</i>/<i>k</i>), necessarily faithfully by Sections 4–5. The normal closure then equals <i>Ek</i>. Since <i>t</i> is already available before the decrease, <i>A</i><sub>5</sub> fixes <i>t</i>. By normality it fixes every conjugate over <i>k</i>, a contradiction.')
p('Take <i>B</i> to be the compositum of these normal closures and the maximal solvable extension of <i>k</i>. Section 2 shows <i>E</i> is not contained in <i>B</i>. Thus Section 3 applies to this prefix, since replay from a larger base with the full group would preclude even the first decrease. We obtain a single factor over <i>k</i>(<i>t</i>) whose splitting field contains <i>E</i>. The same proof allows parameters solvable over <i>k</i> of any degree at this stage.')
head('9    A gonality bound for the exceptional parameters')
p('The degree-<i>n</i> map <i>z</i> ↦ <i>z</i><super>n</super>/(<i>z</i> − 1) has branch permutations an <i>n</i>-cycle, an (<i>n</i> − 1)-cycle and a transposition. Indeed, the extra critical point is <i>n</i>/(<i>n</i> − 1) and is simple. Transitivity and the long cycle with one fixed point give double transitivity. Conjugating the transposition then gives all of <i>S</i><sub>n</sub>. Write <i>X</i> for the smooth projective Galois closure. Its arithmetic and geometric groups coincide.')
p('For a subgroup <i>H</i> of index <i>I</i>, the geometric gonality of <i>X</i>/<i>H</i> is at least <i>I</i>/(2<i>n</i>(<i>n</i> − 1)). Indeed, pull a degree-<i>d</i> function back to <i>X</i>. If invariant under all transpositions it has degree at least <i>n</i>! there. Otherwise compare it with a distinct transposition translate. They coincide at all (<i>n</i> − 2)! points fixed by that transposition above the simple branch value, by the centralizer count 2(<i>n</i> − 2)!/2. Pulling back the diagonal gives 2<i>d</i>|<i>H</i>| ≥ (<i>n</i> − 2)!.')
p('Away from the branch values, a specialization with Galois group <i>H</i> over <i>k</i>(<i>t</i>) gives a <i>k</i>(<i>t</i>)-point of <i>X</i>/<i>H</i> by ordering the roots modulo <i>H</i>. By '+ref('Frey’s theorem','https://arxiv.org/pdf/1608.07549#page=2')+' there are only finitely many such parameters if 4<i>n</i>(<i>n</i> − 1)[<i>k</i>(<i>t</i>) : <i>k</i>] &lt; <i>I</i>. There are only finitely many subgroups for each <i>n</i>.')
end()
page(6,'Checking the index bounds')
p('Let <i>H</i> be the group on all <i>n</i> roots of a separable specialization as in Section 8. It has an orbit of size <i>r</i> on which the induced group <i>G</i> satisfies the lemma’s hypotheses. Counting the choices of this orbit gives')
eq('I = [Sₙ : H]  ≥  binom(n, r) [Sᵣ : G].')
head('10    Orbits with at most fifteen letters')
p('The only possibilities are <i>r</i> = 10 or 12. The kernel acts by flips, so |<i>G</i>| ≤ 120 · 2<super>r/2</super>. The respective indices are at least 945 and 62,370. Since 62,370 = 945 · 66, the lower bound for <i>I</i> from either case is at least 945 times the number of ten-element subsets of an <i>n</i>-element set. Dividing this bound by 4<i>n</i>(<i>n</i> − 1) gives the following sufficient limits.')
data=[['Trinomial degree','10','11','12','13','14','15'],['Maximum parameter degree','2','23','118','433','1,299','3,378']]
for i,row in enumerate(data):
    c.setFillColor(col(pale if i==0 else '#F1F4F8'));c.rect(x,y-25,w,25,fill=1,stroke=0)
    for j,cell in enumerate(row):label(x+9 if j==0 else 195+j*52,y-17,cell,'SB' if i==0 or j==0 else 'S',9.6,teal if i==0 else ink)
    y-=26
y-=9
p('The entries above nine apply to parameters solvable over <i>k</i>. For arbitrary real parameters use the smaller of the table entry and nine, as required by Section 8.',11,16)
head('11    Larger orbits')
p('For <i>r</i> ≥ 16 it suffices to prove [<i>S</i><sub>r</sub> : <i>G</i>] &gt; 36<i>r</i>(<i>r</i> − 1), since the binomial factor in the display is at least <i>n</i>(<i>n</i> − 1)/(<i>r</i>(<i>r</i> − 1)). In the primitive case <i>G</i> cannot contain <i>A</i><sub>r</sub> since it maps onto <i>Q</i>. '+ref('Bochert’s bound','https://www.renyi.hu/~maroti/primitive.pdf')+' gives index at least ⌈<i>r</i>/2⌉!, which suffices from 16 onward.')
p('In the imprimitive case the index is at least half the central binomial coefficient, by the '+ref('partition bound','https://lemmata.iol.berlin/small-index-subgroups')+' for equal blocks. This suffices from 17 onward. At 16, a system of two or four blocks would have solvable top group, so the block kernel must map onto a group containing <i>A</i><sub>5</sub>. Section 5 would then give an impossible action on at most eight letters. The remaining system has eight pairs and index at least 16!/(2<super>8</super> · 8!) = 2,027,025.')
p('<b>Conclusion.</b> For every allowed degree the strict inequality in Section 9 holds. Each of the finitely many parameters, including any branch values, gives only finitely many subfields of its splitting field over <i>k</i>(<i>t</i>). Taking the finite union proves Theorem 2. Removing the degree cap or allowing unrestricted dependence of the parameter on earlier roots remains open in this argument.',box=True)
end()
c.save()

