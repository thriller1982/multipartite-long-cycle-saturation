import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_4 : qGoal base v0 e4 :=
  qIndexed_sound base (p:=[v0, v5, v8, v6, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7])
    (q:=[e8, e7, e5, e9, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6]) (by decide)

theorem q0_5 : qGoal base v0 e5 :=
  qIndexed_sound base (p:=[v0, v1, v2, v7, v5, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6])
    (q:=[e0, e1, e10, e4, e7, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3]) (by decide)

theorem q0_6 : qGoal base v0 e6 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5, v7])
    (q:=[e0, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7, e4]) (by decide)

theorem q0_7 : qGoal base v0 e7 :=
  qIndexed_sound base (p:=[v0, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v6, v8])
    (q:=[e8, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e9, e5]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
