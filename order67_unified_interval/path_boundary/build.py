from pathlib import Path
R=Path(__file__).resolve().parents[1]/'critical_transfer'/'round3'
s=(R/'Cascade.cpp').read_text().replace('M<=113','M<=110')
assert s.count('if(!z)continue;')==1
s=s.replace('if(!z)continue;', '''if(!z)continue;
        int costP=0,inside=0,ex=0;
        for(int i=0;i<a.n;i++){
          if(bit(lost,i))inside+=pc(a.g[i]&lost);
          if(bit(path,i)){
            int b=pc(a.g[i]&lost),p=bit(a.m,i)+bit(f,i);
            int d=7+p-b;
            costP+=104*(d*d/4)+120*d;
            ex+=p-b;
          }
        }
        int U=E-2*(a.n-8)-5-6*z-2*pc(a.m&lost)+inside-ex;
        int baseE=z+inside/2;
        bool poss=false;
        for(int l=0;l<=4-z;l++){
           int H=min((1+z+l)*(1+z+l)/3-baseE,l*(z+1)+l*l/3);
           // every extra omitted vertex sees at most three path vertices
           if(1524*(U-5*l+2*H)+costP+312>=760*(21-z-l))poss=true;
        }
        if(!poss)return false;''')
