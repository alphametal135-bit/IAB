IAB aero - Supabase (قاعدة PostgreSQL) + Vercel - بيانات مشتركة لكل الموظفين

1) Supabase
   - supabase.com -> New project (المجاني). اكتب اسمًا، واختر كلمة سر لقاعدة البيانات واحفظها.
   - اختر Region الأقرب لمنطقة Vercel (الافتراضية في أمريكا الشرقية).
   - بعد الإنشاء اضغط Connect -> اختر "Transaction pooler" (منفذ 6543) -> انسخ الرابط.
   - استبدل [YOUR-PASSWORD] بكلمة السر، وأضف في آخره  ?sslmode=require  لو مش موجود.

2) GitHub
   - احذف كل الملفات القديمة من المستودع (index.html و aerotrace_py.txt وأي app.py أو aerotrace.py قديم).
   - ارفع هذه الملفات الثلاثة في الجذر: aerotrace.py و app.py و requirements.txt

3) Vercel
   - Settings -> Environment Variables:
       DATABASE_URL = (الرابط من الخطوة 1)
       AEROTRACE_ADMIN_PASSWORD = كلمة سر قوية للمدير (8 أحرف أو أكثر)
   - Deployments -> Redeploy.

4) افتح  https://اسم-مشروعك.vercel.app/api/health
   - لو ظهر ok:true يبقى كل شيء تمام، افتح الموقع وادخل بـ admin.
   - لو ظهر خطأ، صوّره وابعته.

بعد أول دخول ناجح احذف AEROTRACE_ADMIN_PASSWORD من Vercel.
