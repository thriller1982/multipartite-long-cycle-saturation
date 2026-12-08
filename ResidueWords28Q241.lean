import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q22_40 : qGoal base v22 e40 :=
  qIndexed_sound base (p:=[v22, v20, v21, v17, v16, v18, v14, v10, v27, v23, v19, v15, v12, v13, v9, v25, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3])
    (q:=[e28, e27, e24, e21, e22, e19, e13, e38, e32, e26, e20, e17, e15, e12, e36, e33, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2]) (by decide)

theorem q22_41 : qGoal base v22 e41 :=
  qIndexed_sound base (p:=[v22, v20, v21, v17, v16, v18, v14, v12, v13, v9, v25, v24, v26, v11, v15, v19, v23, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4])
    (q:=[e28, e27, e24, e21, e22, e19, e16, e15, e12, e36, e33, e34, e37, e14, e20, e26, e32, e38, e40, e2, e1, e0, e8, e7, e5, e3]) (by decide)

theorem q23_0 : qGoal base v23 e0 :=
  qIndexed_sound base (p:=[v23, v27, v10, v3, v2, v1, v6, v8, v5, v7, v4, v11, v26, v24, v25, v21, v20, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0])
    (q:=[e32, e38, e40, e2, e1, e9, e5, e7, e4, e6, e41, e37, e34, e33, e30, e27, e28, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39]) (by decide)

theorem q23_1 : qGoal base v23 e1 :=
  qIndexed_sound base (p:=[v23, v19, v15, v12, v13, v9, v25, v24, v27, v10, v14, v18, v16, v17, v21, v20, v22, v26, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e26, e20, e17, e15, e12, e36, e33, e35, e38, e13, e19, e22, e21, e24, e27, e28, e31, e37, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
