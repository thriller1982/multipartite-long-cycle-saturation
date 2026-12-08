import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q17_18 : qGoal base v17 e18 :=
  qIndexed_sound base (p:=[v17, v16, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9, v13])
    (q:=[e21, e22, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36, e12]) (by decide)

theorem q17_19 : qGoal base v17 e19 :=
  qIndexed_sound base (p:=[v17, v16, v18, v22, v20, v21, v25, v9, v13, v12, v15, v19, v23, v27, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14])
    (q:=[e21, e22, e25, e28, e27, e30, e36, e12, e15, e17, e20, e26, e32, e35, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13]) (by decide)

theorem q17_20 : qGoal base v17 e20 :=
  qIndexed_sound base (p:=[v17, v16, v19, v23, v27, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14, v18, v22, v20, v21, v25, v9, v13, v12, v15])
    (q:=[e21, e23, e26, e32, e35, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13, e19, e25, e28, e27, e30, e36, e12, e15, e17]) (by decide)

theorem q17_21 : qGoal base v17 e21 :=
  qIndexed_sound base (p:=[v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16])
    (q:=[e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
