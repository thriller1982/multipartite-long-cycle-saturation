import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q10_40 : qGoal base v10 e40 :=
  qIndexed_sound base (p:=[v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q10_41 : qGoal base v10 e41 :=
  qIndexed_sound base (p:=[v10, v3, v8, v6, v4, v7, v2, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11])
    (q:=[e40, e11, e5, e3, e6, e10, e1, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37]) (by decide)

theorem q11_0 : qGoal base v11 e0 :=
  qIndexed_sound base (p:=[v11, v4, v7, v5, v8, v6, v1, v2, v3, v10, v27, v23, v20, v21, v25, v24, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0])
    (q:=[e41, e6, e4, e7, e5, e9, e1, e2, e40, e38, e32, e29, e27, e30, e33, e34, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39]) (by decide)

theorem q11_1 : qGoal base v11 e1 :=
  qIndexed_sound base (p:=[v11, v4, v6, v8, v5, v7, v2, v3, v10, v27, v23, v20, v21, v25, v24, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0, v1])
    (q:=[e41, e3, e5, e7, e4, e10, e2, e40, e38, e32, e29, e27, e30, e33, e34, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
