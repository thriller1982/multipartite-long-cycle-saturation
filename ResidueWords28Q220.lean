import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q20_40 : qGoal base v20 e40 :=
  qIndexed_sound base (p:=[v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v27, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e38, e32, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q20_41 : qGoal base v20 e41 :=
  qIndexed_sound base (p:=[v20, v21, v17, v16, v18, v22, v26, v11, v15, v19, v23, v27, v24, v25, v9, v13, v12, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e27, e24, e21, e22, e25, e31, e37, e14, e20, e26, e32, e35, e33, e36, e12, e15, e16, e13, e40, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem q21_0 : qGoal base v21 e0 :=
  qIndexed_sound base (p:=[v21, v25, v24, v27, v10, v3, v2, v1, v6, v8, v5, v7, v4, v11, v26, v22, v20, v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v0])
    (q:=[e30, e33, e35, e38, e40, e2, e1, e9, e5, e7, e4, e6, e41, e37, e31, e28, e29, e26, e20, e17, e16, e19, e22, e21, e18, e12, e39]) (by decide)

theorem q21_1 : qGoal base v21 e1 :=
  qIndexed_sound base (p:=[v21, v17, v16, v18, v14, v10, v27, v24, v25, v9, v13, v12, v15, v19, v23, v20, v22, v26, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e24, e21, e22, e19, e13, e38, e35, e33, e36, e12, e15, e17, e20, e26, e29, e28, e31, e37, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
