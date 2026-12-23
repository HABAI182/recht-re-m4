p='AutoMath/RechtReP0Core/Level.lean'
s=open(p,encoding='utf8').read()
s=s.replace("""      show r + 1 + q = r + (q + 1) by omega]
    ring
""","""      show r + 1 + q = r + (q + 1) by omega]
    exact add_left_comm _ _ _
""")
s=s.replace("""      (mkFeats sl S.gens) M) s = ∑ i ∈ range (sl.length * f), ∑ j ∈ range (sl.length * f), G i j := by""","""      (mkFeats sl S.gens) M) s =
      ∑ i ∈ range (sl.length * f), ∑ j ∈ range (sl.length * f), G i j := by""")
open(p,'w',encoding='utf8',newline='\n').write(s)
