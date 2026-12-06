import java.awt.event.KeyEvent;
import java.awt.image.BufferedImage;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.sql.SQLException;
import javax.sql.DataSource;
import javax.swing.JOptionPane;

final class BeanDeviceAccess {
    void inspect(KeyEvent event, BufferedImage image, File path, InputStream stream, DataSource data)
            throws IOException, SQLException {
        JOptionPane.showMessageDialog(null, "Ready");
        event.getKeyChar();
        image.getRGB(0, 0);
        path.isFile();
        path.list();
        stream.read();
        path.getName();
        data.getConnection();
    }
}
