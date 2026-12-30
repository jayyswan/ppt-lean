exec(open('work/lev.py').read().split('def lv')[0].replace('if np.isreal(x):yield np.polyval(co,x.real)','if np.isreal(x):\n            print(h,w,x,3*x+co[1],np.polyval(co,x.real));yield 0'))
lev(np.array([-144801096,-109882503,-86323776,-48902358,-15899886,49515441,81669641,133349376,141275162])*1e-8)
